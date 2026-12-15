//! Planner solver (`ConsolidateResponseEncoding`) for `repeated-response-encoding`.
//!
//! Strictly separates behavioral bug-fixes from equivalence refactors: refuses consolidation
//! whenever any site strips leading UTF-8 BOM (`total_bom_failures > 0`). When all sites already
//! preserve UTF-8 BOM (`ignoreBOM: true`), consolidates shared non-stateful media regexes and a
//! synchronous `chooseEncoder` into a private zero-import leaf (`body-encoding.ts`), updates
//! standalone single-file package siblings with a local nullable decoder before their single
//! `await` (zero cross-package imports), proves exact trace equivalence with the independent
//! symbolic oracle, and submits the atomic multi-file move to `Judge::judge`.

use super::{Edit, Generator, Move, MoveKind, PlanCx, Proof, Step, syntax};
use crate::front::rewrite::response_encoding::synthesize_response_encoding_plan;
use crate::model::FileId;
use crate::rules::response_encoding::{RULE, detect};
use std::collections::BTreeMap;

pub struct ConsolidateResponseEncoding;

impl Generator for ConsolidateResponseEncoding {
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
        let program = cx.program;
        let mut by_primary: BTreeMap<(FileId, u32, u32), Vec<usize>> = BTreeMap::new();
        for (aim, rep) in cx.reported.iter().enumerate() {
            if rep.finding.rule.name() != RULE.id {
                continue;
            }
            let Some(file) = program.file(&rep.finding.path) else { continue };
            by_primary.entry((file, rep.finding.span.start, rep.finding.span.end)).or_default().push(aim);
        }
        if by_primary.is_empty() {
            return Vec::new();
        }

        let mut moves = Vec::new();
        for group in detect(program) {
            if cx.budget.expired() {
                break;
            }
            // Refuse equivalence refactoring until every site preserves UTF-8 BOM.
            if group.total_bom_failures > 0 {
                continue;
            }
            let primary = &group.primary_members[0];
            let site = &program.files[primary.file].response_encoding.sites[primary.site_index];
            let key = (primary.file, site.span.start, site.span.end);
            let Some(aims) = by_primary.remove(&key) else { continue };

            let Some(plan) = synthesize_response_encoding_plan(program, &group) else {
                continue;
            };

            let mut edits = Vec::with_capacity(plan.candidate.edits.len() + 1);
            let mut first_at = None;
            let mut valid = true;
            for rep in plan.candidate.edits {
                let Some(src) = program.snapshot.text(&program.files[rep.file].path) else {
                    valid = false;
                    break;
                };
                let span = syntax::span(src, rep.start as usize..rep.end as usize);
                if first_at.is_none() {
                    first_at = Some((rep.file, span));
                }
                edits.push(Edit::Rewrite { file: rep.file, span, text: rep.text });
            }
            if !valid {
                continue;
            }
            let (leaf_path, leaf_text) = plan.created_file;
            edits.push(Edit::Create { path: leaf_path, text: leaf_text });

            moves.push(Move {
                kind: MoveKind::CleanArchitecture,
                edits,
                aims,
                proof: Proof::Semantic { strategy: plan.candidate.strategy, cascading: plan.candidate.cascading },
                steps: vec![Step { text: plan.candidate.step, at: first_at }],
                text: plan.candidate.text,
            });
        }
        moves
    }
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::front::rewrite::response_encoding::{
        ResponseEncodingProofError, synthesize_response_encoding_plan, verify_composed_patch, verify_response_encoding_equivalence,
    };
    use crate::model::{FileId, RepoPath};
    use crate::output::Sort;
    use crate::plan::patch::Patch;
    use crate::plan::recheck::Judge;
    use crate::rules::response_encoding::detect;
    use crate::snapshot::Snapshot;
    use crate::targets::Extents;
    use crate::{diff, impact, plan, program, targets, view};
    use std::collections::BTreeMap;
    use std::sync::Arc;

    const TSCONFIG_JSON: &str = r#"{
  "compilerOptions": {
    "strict": true,
    "noUnusedParameters": true,
    "target": "ES2022",
    "module": "ESNext",
    "moduleResolution": "Bundler",
    "lib": ["ES2022", "DOM"]
  }
}"#;

    const ROOT_PKG_JSON: &str = r#"{
  "name": "hono-shape",
  "private": true,
  "type": "module",
  "workspaces": ["adapters/*"],
  "exports": {
    ".": "./src/index.ts",
    "./aws-lambda": "./src/adapter/aws-lambda/handler.ts",
    "./lambda-edge": "./src/adapter/lambda-edge/handler.ts"
  }
}"#;

    const STANDALONE_AWS_PKG_JSON: &str = r#"{
  "name": "@hono-shape/aws-lambda",
  "private": true,
  "type": "module",
  "exports": {
    ".": "./src/handler.ts"
  }
}"#;

    const STANDALONE_EDGE_PKG_JSON: &str = r#"{
  "name": "@hono-shape/lambda-edge",
  "private": true,
  "type": "module",
  "exports": {
    ".": "./src/handler.ts"
  }
}"#;

    const ENCODE_BASE64_TS: &str = r#"export function encodeBase64(buf: ArrayBuffer): string {
  const bytes = new Uint8Array(buf)
  let out = ''
  for (let i = 0; i < bytes.length; i++) {
    out += String.fromCharCode(bytes[i])
  }
  return out
}
"#;

    const MAIN_AWS_PARENT_TS: &str = r#"import { encodeBase64 } from '../../utils/encode'

const TEXT_MEDIA_RE = /^(text\/(plain|html|css|javascript|csv)|application\/(json|xml))/i
const IDENTITY_CODING_RE = /^(identity|)$/i

export const isContentTypeBinary = (contentType: string): boolean => {
  return !TEXT_MEDIA_RE.test(contentType)
}

export const isContentEncodingBinary = (contentEncoding: string | null): boolean => {
  if (contentEncoding === null) {
    return false
  }
  return !IDENTITY_CODING_RE.test(contentEncoding)
}

export interface AwsResult {
  statusCode: number
  headers: Record<string, string>
  body: string
  isBase64Encoded: boolean
}

export async function createAwsResult(
  res: Response,
  headers: Record<string, string>,
  customIsBinary?: (ct: string) => boolean
): Promise<AwsResult> {
  res.headers.forEach((value, key) => {
    headers[key] = value
  })
  const contentType = res.headers.get('content-type') ?? ''
  let isBase64Encoded = (customIsBinary ?? isContentTypeBinary)(contentType)
  if (!isBase64Encoded) {
    const contentEncoding = res.headers.get('content-encoding')
    isBase64Encoded = isContentEncodingBinary(contentEncoding)
  }
  const body = isBase64Encoded ? encodeBase64(await res.arrayBuffer()) : await res.text()
  return { statusCode: res.status, headers, body, isBase64Encoded }
}
"#;

    const MAIN_EDGE_PARENT_TS: &str = r#"import { encodeBase64 } from '../../utils/encode'

const TEXT_MEDIA_RE = /^(text\/(plain|html|css|javascript|csv)|application\/(json|xml))/i
const IDENTITY_CODING_RE = /^(identity|)$/i

export const isContentTypeBinary = (contentType: string): boolean => {
  return !TEXT_MEDIA_RE.test(contentType)
}

export const isContentEncodingBinary = (contentEncoding: string | null): boolean => {
  if (contentEncoding === null) {
    return false
  }
  return !IDENTITY_CODING_RE.test(contentEncoding)
}

export interface EdgeResult {
  status: string
  body?: string
  bodyEncoding?: 'base64' | 'text'
}

export async function createEdgeResult(res: Response): Promise<EdgeResult> {
  if (res.status === 204) {
    return { status: '204' }
  }
  const contentEncoding = res.headers.get('content-encoding')
  const contentType = res.headers.get('content-type') ?? ''
  const isBase64Encoded = isContentEncodingBinary(contentEncoding) || isContentTypeBinary(contentType)
  const body = isBase64Encoded ? encodeBase64(await res.arrayBuffer()) : await res.text()
  return isBase64Encoded
    ? { status: String(res.status), body, bodyEncoding: 'base64' }
    : { status: String(res.status), body, bodyEncoding: 'text' }
}
"#;

    const MAIN_AWS_FIXED_TS: &str = r#"import { encodeBase64 } from '../../utils/encode'

const TEXT_MEDIA_RE = /^(text\/(plain|html|css|javascript|csv)|application\/(json|xml))/i
const IDENTITY_CODING_RE = /^(identity|)$/i

export const isContentTypeBinary = (contentType: string): boolean => {
  return !TEXT_MEDIA_RE.test(contentType)
}

export const isContentEncodingBinary = (contentEncoding: string | null): boolean => {
  if (contentEncoding === null) {
    return false
  }
  return !IDENTITY_CODING_RE.test(contentEncoding)
}

export interface AwsResult {
  statusCode: number
  headers: Record<string, string>
  body: string
  isBase64Encoded: boolean
}

export async function createAwsResult(
  res: Response,
  headers: Record<string, string>,
  customIsBinary?: (ct: string) => boolean
): Promise<AwsResult> {
  res.headers.forEach((value, key) => {
    headers[key] = value
  })
  const contentType = res.headers.get('content-type') ?? ''
  let isBase64Encoded = (customIsBinary ?? isContentTypeBinary)(contentType)
  if (!isBase64Encoded) {
    const contentEncoding = res.headers.get('content-encoding')
    isBase64Encoded = isContentEncodingBinary(contentEncoding)
  }
  const body = isBase64Encoded
    ? encodeBase64(await res.arrayBuffer())
    : new TextDecoder('utf-8', { ignoreBOM: true }).decode(await res.arrayBuffer())
  return { statusCode: res.status, headers, body, isBase64Encoded }
}
"#;

    const MAIN_EDGE_FIXED_TS: &str = r#"import { encodeBase64 } from '../../utils/encode'

const TEXT_MEDIA_RE = /^(text\/(plain|html|css|javascript|csv)|application\/(json|xml))/i
const IDENTITY_CODING_RE = /^(identity|)$/i

export const isContentTypeBinary = (contentType: string): boolean => {
  return !TEXT_MEDIA_RE.test(contentType)
}

export const isContentEncodingBinary = (contentEncoding: string | null): boolean => {
  if (contentEncoding === null) {
    return false
  }
  return !IDENTITY_CODING_RE.test(contentEncoding)
}

export interface EdgeResult {
  status: string
  body?: string
  bodyEncoding?: 'base64' | 'text'
}

export async function createEdgeResult(res: Response): Promise<EdgeResult> {
  if (res.status === 204) {
    return { status: '204' }
  }
  const contentEncoding = res.headers.get('content-encoding')
  const contentType = res.headers.get('content-type') ?? ''
  const isBase64Encoded = isContentEncodingBinary(contentEncoding) || isContentTypeBinary(contentType)
  const body = isBase64Encoded
    ? encodeBase64(await res.arrayBuffer())
    : new TextDecoder('utf-8', { ignoreBOM: !false }).decode(await res.arrayBuffer())
  return isBase64Encoded
    ? { status: String(res.status), body, bodyEncoding: 'base64' }
    : { status: String(res.status), body, bodyEncoding: 'text' }
}
"#;

    const STANDALONE_AWS_PARENT_TS: &str = r#"import { encodeBase64 } from './encode'

const TEXT_MEDIA_RE = /^(text\/(plain|html|css|javascript|csv)|application\/(json|xml))/i
const IDENTITY_CODING_RE = /^(identity|)$/i

export const isContentTypeBinary = (contentType: string): boolean => {
  return !TEXT_MEDIA_RE.test(contentType)
}

export const isContentEncodingBinary = (contentEncoding: string | null): boolean => {
  if (contentEncoding === null) {
    return false
  }
  return !IDENTITY_CODING_RE.test(contentEncoding)
}

export interface AwsResult {
  statusCode: number
  headers: Record<string, string>
  body: string
  isBase64Encoded: boolean
}

export async function createAwsResult(
  res: Response,
  headers: Record<string, string>,
  customIsBinary?: (ct: string) => boolean
): Promise<AwsResult> {
  res.headers.forEach((value, key) => {
    headers[key] = value
  })
  const contentType = res.headers.get('content-type') ?? ''
  let isBase64Encoded = (customIsBinary ?? isContentTypeBinary)(contentType)
  if (!isBase64Encoded) {
    const contentEncoding = res.headers.get('content-encoding')
    isBase64Encoded = isContentEncodingBinary(contentEncoding)
  }
  const body = isBase64Encoded ? encodeBase64(await res.arrayBuffer()) : await res.text()
  return { statusCode: res.status, headers, body, isBase64Encoded }
}
"#;

    const STANDALONE_EDGE_PARENT_TS: &str = r#"import { encodeBase64 } from './encode'

const TEXT_MEDIA_RE = /^(text\/(plain|html|css|javascript|csv)|application\/(json|xml))/i
const IDENTITY_CODING_RE = /^(identity|)$/i

export const isContentTypeBinary = (contentType: string): boolean => {
  return !TEXT_MEDIA_RE.test(contentType)
}

export const isContentEncodingBinary = (contentEncoding: string | null): boolean => {
  if (contentEncoding === null) {
    return false
  }
  return !IDENTITY_CODING_RE.test(contentEncoding)
}

export interface EdgeResult {
  status: string
  body?: string
  bodyEncoding?: 'base64' | 'text'
}

export async function createEdgeResult(res: Response): Promise<EdgeResult> {
  if (res.status === 204) {
    return { status: '204' }
  }
  const contentEncoding = res.headers.get('content-encoding')
  const contentType = res.headers.get('content-type') ?? ''
  const isBase64Encoded = isContentEncodingBinary(contentEncoding) || isContentTypeBinary(contentType)
  const body = isBase64Encoded ? encodeBase64(await res.arrayBuffer()) : await res.text()
  return isBase64Encoded
    ? { status: String(res.status), body, bodyEncoding: 'base64' }
    : { status: String(res.status), body, bodyEncoding: 'text' }
}
"#;

    const STANDALONE_AWS_FIXED_TS: &str = r#"import { encodeBase64 } from './encode'

const TEXT_MEDIA_RE = /^(text\/(plain|html|css|javascript|csv)|application\/(json|xml))/i
const IDENTITY_CODING_RE = /^(identity|)$/i

export const isContentTypeBinary = (contentType: string): boolean => {
  return !TEXT_MEDIA_RE.test(contentType)
}

export const isContentEncodingBinary = (contentEncoding: string | null): boolean => {
  if (contentEncoding === null) {
    return false
  }
  return !IDENTITY_CODING_RE.test(contentEncoding)
}

export interface AwsResult {
  statusCode: number
  headers: Record<string, string>
  body: string
  isBase64Encoded: boolean
}

export async function createAwsResult(
  res: Response,
  headers: Record<string, string>,
  customIsBinary?: (ct: string) => boolean
): Promise<AwsResult> {
  res.headers.forEach((value, key) => {
    headers[key] = value
  })
  const contentType = res.headers.get('content-type') ?? ''
  let isBase64Encoded = (customIsBinary ?? isContentTypeBinary)(contentType)
  if (!isBase64Encoded) {
    const contentEncoding = res.headers.get('content-encoding')
    isBase64Encoded = isContentEncodingBinary(contentEncoding)
  }
  const body = isBase64Encoded
    ? encodeBase64(await res.arrayBuffer())
    : new TextDecoder('utf-8', { ignoreBOM: true }).decode(await res.arrayBuffer())
  return { statusCode: res.status, headers, body, isBase64Encoded }
}
"#;

    const STANDALONE_EDGE_FIXED_TS: &str = r#"import { encodeBase64 } from './encode'

const TEXT_MEDIA_RE = /^(text\/(plain|html|css|javascript|csv)|application\/(json|xml))/i
const IDENTITY_CODING_RE = /^(identity|)$/i

export const isContentTypeBinary = (contentType: string): boolean => {
  return !TEXT_MEDIA_RE.test(contentType)
}

export const isContentEncodingBinary = (contentEncoding: string | null): boolean => {
  if (contentEncoding === null) {
    return false
  }
  return !IDENTITY_CODING_RE.test(contentEncoding)
}

export interface EdgeResult {
  status: string
  body?: string
  bodyEncoding?: 'base64' | 'text'
}

export async function createEdgeResult(res: Response): Promise<EdgeResult> {
  if (res.status === 204) {
    return { status: '204' }
  }
  const contentEncoding = res.headers.get('content-encoding')
  const contentType = res.headers.get('content-type') ?? ''
  const isBase64Encoded = isContentEncodingBinary(contentEncoding) || isContentTypeBinary(contentType)
  const body = isBase64Encoded
    ? encodeBase64(await res.arrayBuffer())
    : new TextDecoder('utf-8', { ignoreBOM: true }).decode(await res.arrayBuffer())
  return isBase64Encoded
    ? { status: String(res.status), body, bodyEncoding: 'base64' }
    : { status: String(res.status), body, bodyEncoding: 'text' }
}
"#;

    const ROOT_INDEX_TS: &str = r#"export { createAwsResult, isContentTypeBinary, isContentEncodingBinary } from './adapter/aws-lambda/handler'
export { createEdgeResult } from './adapter/lambda-edge/handler'
"#;

    fn run_planner(files: &[(&str, &str)], only_rules: &[&str]) -> (crate::program::Analysis, Policy, crate::plan::Plan) {
        let snapshot = Snapshot::from_texts(files);
        let only: Vec<String> = only_rules.iter().map(|s| (*s).to_string()).collect();
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &only, ignore: &[], allow: None }).unwrap();
        let analysis = program::analyze(&snapshot, &policy).unwrap();
        let raw = analysis.findings.clone();
        let mut reported = diff::full_scan(&analysis.program, analysis.findings.clone(), &policy);
        let model = impact::Model::new(&analysis.program);
        view::arrange(&mut reported, Sort::Priority, &model);
        let impacts: Vec<u64> = reported.iter().map(|r| model.impact(r)).collect();
        let tgts = targets::synthesize(&reported, &impacts, &Extents::of(&analysis.program, |_| true), &snapshot);
        let result = plan::run(&analysis.program, &policy, &reported, &tgts, raw);
        (analysis, policy, result)
    }

    #[test]
    fn hono_parent_proves_exact_3124_of_15624_bom_failures_and_refuses_equivalence_refactor() {
        let files = [
            ("package.json", ROOT_PKG_JSON),
            ("tsconfig.json", TSCONFIG_JSON),
            ("src/index.ts", ROOT_INDEX_TS),
            ("src/utils/encode.ts", ENCODE_BASE64_TS),
            ("src/adapter/aws-lambda/handler.ts", MAIN_AWS_PARENT_TS),
            ("src/adapter/lambda-edge/handler.ts", MAIN_EDGE_PARENT_TS),
            ("adapters/aws-lambda/package.json", STANDALONE_AWS_PKG_JSON),
            ("adapters/aws-lambda/src/encode.ts", ENCODE_BASE64_TS),
            ("adapters/aws-lambda/src/handler.ts", STANDALONE_AWS_PARENT_TS),
            ("adapters/lambda-edge/package.json", STANDALONE_EDGE_PKG_JSON),
            ("adapters/lambda-edge/src/encode.ts", ENCODE_BASE64_TS),
            ("adapters/lambda-edge/src/handler.ts", STANDALONE_EDGE_PARENT_TS),
        ];

        let (analysis, _policy, result) = run_planner(&files, &["repeated-response-encoding"]);
        let groups = detect(&analysis.program);
        assert_eq!(groups.len(), 1);
        let g = &groups[0];
        assert_eq!(g.total_sites(), 4);
        assert_eq!(g.total_checked, 15_624);
        assert_eq!(g.total_bom_failures, 3_124);
        assert_eq!(g.failing_sites, 4);
        assert_eq!(g.shortest_counterexample.as_deref(), Some("\u{FEFF}"));

        // Must strictly refuse equivalence consolidation while BOM stripping remains!
        assert!(synthesize_response_encoding_plan(&analysis.program, g).is_none());
        assert_eq!(result.endstate.findings_cured, 0);
        assert!(result.endstate.patch.files.is_empty());
    }

    #[test]
    fn hono_fixed_5_file_dual_oracle_catches_ignore_bom_false_1562_and_return_zero() {
        let files = [
            ("package.json", ROOT_PKG_JSON),
            ("tsconfig.json", TSCONFIG_JSON),
            ("src/index.ts", ROOT_INDEX_TS),
            ("src/utils/encode.ts", ENCODE_BASE64_TS),
            ("src/adapter/aws-lambda/handler.ts", MAIN_AWS_FIXED_TS),
            ("src/adapter/lambda-edge/handler.ts", MAIN_EDGE_FIXED_TS),
            ("adapters/aws-lambda/package.json", STANDALONE_AWS_PKG_JSON),
            ("adapters/aws-lambda/src/encode.ts", ENCODE_BASE64_TS),
            ("adapters/aws-lambda/src/handler.ts", STANDALONE_AWS_FIXED_TS),
            ("adapters/lambda-edge/package.json", STANDALONE_EDGE_PKG_JSON),
            ("adapters/lambda-edge/src/encode.ts", ENCODE_BASE64_TS),
            ("adapters/lambda-edge/src/handler.ts", STANDALONE_EDGE_FIXED_TS),
        ];

        // Run with ordinary default policy (`only = []`) so the native TypeScript 7.1 checker
        // and all default rules (including `asymmetric-clone-edit` and `prototype-pollution-key`) run in Judge!
        let (analysis, policy, result) = run_planner(&files, &[]);
        let groups = detect(&analysis.program);
        assert_eq!(groups.len(), 1);
        let g = &groups[0];
        assert_eq!(g.total_sites(), 4);
        assert_eq!(g.total_checked, 15_624);
        assert_eq!(g.total_bom_failures, 0);
        let leaf_path = g.leaf_path.clone().expect("private leaf path must be chosen");
        assert_eq!(leaf_path.as_str(), "src/adapter/body-encoding.ts");

        // Full 5-file atomic refactor passes Judge with 0 regressions.
        assert!(result.endstate.findings_cured >= 1);
        assert!(result.endstate.verified_zero_regressions);
        let re_move_idx = result
            .moves
            .iter()
            .position(|m| matches!(m.mv.proof, crate::plan::Proof::Semantic { strategy: "consolidate-response-encoding", .. }))
            .expect("consolidate-response-encoding move must be verified by Judge");
        let re_patch = &result.patches[re_move_idx];
        assert_eq!(re_patch.files.len(), 5, "expected 5-file patch (leaf + 2 main + 2 standalone)");

        let primary_ids: std::collections::BTreeSet<FileId> = g.primary_members.iter().map(|m| m.file).collect();
        let sibling_ids: std::collections::BTreeSet<FileId> = g.sibling_members.iter().map(|m| m.file).collect();
        let mut primary_after: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
        let mut sibling_after: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
        let mut valid_leaf = None;

        for change in &re_patch.files {
            if change.path == leaf_path {
                valid_leaf = change.after.as_deref().map(str::to_owned);
            } else if let Some(fid) = analysis.program.file(&change.path) {
                let text = Arc::clone(change.after.as_ref().unwrap());
                if primary_ids.contains(&fid) {
                    primary_after.insert(fid, text);
                } else if sibling_ids.contains(&fid) {
                    sibling_after.insert(fid, text);
                }
            }
        }
        let valid_leaf = valid_leaf.expect("created leaf must be in patch");
        assert_eq!(primary_after.len(), 2);
        assert_eq!(sibling_after.len(), 2);

        // 1. Clean 5-file patch passes independent symbolic trace verifier.
        assert_eq!(verify_response_encoding_equivalence(&analysis.program, &leaf_path, &valid_leaf, &primary_after, &sibling_after), Ok(4));
        assert!(verify_composed_patch(&analysis.program, re_patch));

        let mutate_leaf_patch = |new_leaf: &str| -> Patch {
            let applied = re_patch.apply(&analysis.program.snapshot).unwrap();
            let mut next_files: Vec<(String, String)> = applied
                .texts()
                .map(|(p, t)| {
                    if *p == leaf_path {
                        (p.as_str().to_string(), new_leaf.to_string())
                    } else {
                        (p.as_str().to_string(), t.as_ref().to_string())
                    }
                })
                .collect();
            next_files.sort_by(|a, b| a.0.cmp(&b.0));
            let refs: Vec<(&str, &str)> = next_files.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect();
            let mutated_snap = Snapshot::from_texts(&refs);
            Patch::between(&analysis.program.snapshot, &mutated_snap).unwrap()
        };

        // 2. Deliberately broken same-type `ignoreBOM: false` mutation in shared helper:
        //    Judge alone reports 0 regressions (types still match!), yet the independent symbolic
        //    oracle MUST catch and reject it with EXACT 1,562 mismatches, first at "EF BB BF"!
        let broken_bom_leaf = valid_leaf.replace("ignoreBOM: true", "ignoreBOM: false");
        assert_ne!(broken_bom_leaf, valid_leaf);

        let broken_bom_patch = mutate_leaf_patch(&broken_bom_leaf);
        let judge = Judge::at(&analysis.program, &policy, analysis.findings.clone());
        let judged_bom = judge.judge(&broken_bom_patch).expect("Judge runs on same-type broken BOM patch");
        assert!(
            judged_bom.regressions.is_empty(),
            "same-type ignoreBOM: false mutation has 0 Judge regressions, proving why independent oracle is required: {:?}",
            judged_bom.regressions
        );

        let err = verify_response_encoding_equivalence(&analysis.program, &leaf_path, &broken_bom_leaf, &primary_after, &sibling_after)
            .expect_err("independent symbolic oracle must reject ignoreBOM: false");
        assert!(
            matches!(
                err,
                ResponseEncodingProofError::BehaviorMismatch {
                    mismatches: 1_562,
                    total_words: 7_812,
                    ref first_witness_hex,
                    ..
                } if first_witness_hex == "EF BB BF"
            ),
            "expected BehaviorMismatch(1562/7812, EF BB BF), got {err:?}"
        );
        assert!(!verify_composed_patch(&analysis.program, &broken_bom_patch), "composed patch verifier must reject ignoreBOM: false");

        // 3. Type-invalid `return 0` variant in shared helper: blocked by BOTH Judge (new TS2322 & TS6133)
        //    AND the independent symbolic verifier (OutsideHelperGrammar)!
        let return_zero_leaf = valid_leaf.replace("return encodeBinary", "return 0");
        assert_ne!(return_zero_leaf, valid_leaf);
        let return_zero_patch = mutate_leaf_patch(&return_zero_leaf);
        let judged_zero = judge.judge(&return_zero_patch).expect("Judge evaluates return 0 mutation");
        assert!(
            judged_zero.regressions.iter().any(|(_, msg)| msg.contains("TS2322"))
                && judged_zero.regressions.iter().any(|(_, msg)| msg.contains("TS6133")),
            "Judge must block type-invalid `return 0` with TS2322 and TS6133: {:?}",
            judged_zero.regressions
        );
        let err_zero =
            verify_response_encoding_equivalence(&analysis.program, &leaf_path, &return_zero_leaf, &primary_after, &sibling_after)
                .expect_err("independent verifier must reject return 0");
        assert!(matches!(err_zero, ResponseEncodingProofError::OutsideHelperGrammar { .. }), "got {err_zero:?}");

        // 4. Async leaf mutation (extra promise/await boundary) rejected by independent verifier.
        let async_leaf = valid_leaf.replace("export function chooseEncoder", "export async function chooseEncoder");
        let err_async = verify_response_encoding_equivalence(&analysis.program, &leaf_path, &async_leaf, &primary_after, &sibling_after)
            .expect_err("async leaf helper must be rejected");
        assert!(matches!(err_async, ResponseEncodingProofError::LeafAsyncBoundary { .. }), "got {err_async:?}");

        // 5. Diagnostic-masking check: if a rewritten caller drops a pre-existing prototype-pollution-key
        //    warning, independent verifier rejects it with DiagnosticMasked!
        let aws_fid = analysis.program.file(&RepoPath::new("src/adapter/aws-lambda/handler.ts")).unwrap();
        let mut masked_primary = primary_after.clone();
        let masked_aws = primary_after[&aws_fid].replace("headers[key] = value", "if (key !== '__proto__') headers[key] = value");
        masked_primary.insert(aws_fid, Arc::from(masked_aws));
        let err_masked = verify_response_encoding_equivalence(&analysis.program, &leaf_path, &valid_leaf, &masked_primary, &sibling_after)
            .expect_err("dropping pre-existing prototype-pollution-key must fail verification");
        assert!(
            matches!(err_masked, ResponseEncodingProofError::DiagnosticMasked { ref rule, before: 1, after: 0, .. } if rule == "prototype-pollution-key"),
            "expected DiagnosticMasked(prototype-pollution-key, 1 -> 0), got {err_masked:?}"
        );
    }
}
