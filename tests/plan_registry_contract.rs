//! End-to-end tests for `unpaired-registry-contract` and the `RegistryContract` multi-file
//! compile-time paired registry contract prover & verified auto-refactor.

mod support;

use serde_json::Value;
use std::fs;
use std::path::Path;
use std::sync::Arc;
use support::{code, json, slopzero, write};
use tempfile::{TempDir, tempdir};
use tsrs_compiler::{Context, ProgramOptions};
use tsrs_core::P;
use tsrs_lint::engine::ConfigHost;
use tsrs_vfs::{FS, bundled, osvfs, wrapvfs};

const PKG: (&str, &str) = ("package.json", r#"{ "name": "wire-demo", "private": true, "type": "module", "main": "src/index.ts" }"#);

const TSCONFIG: (&str, &str) = (
    "tsconfig.json",
    r#"{
  "compilerOptions": {
    "strict": true,
    "verbatimModuleSyntax": true,
    "module": "esnext",
    "moduleResolution": "bundler",
    "target": "es2022",
    "noEmit": true
  },
  "include": ["src/**/*.ts"]
}"#,
);

/// Compile `dir/tsconfig.json` with the in-process TypeScript 7.1 (`tsrs`) checker and return
/// `(file_name, diagnostic_code, message)` for every syntactic and semantic diagnostic.
fn tsrs_diagnostics(dir: &Path) -> Vec<(String, i32, String)> {
    let dir = dir.canonicalize().unwrap();
    std::thread::Builder::new()
        .stack_size(16 * 1024 * 1024)
        .spawn(move || {
            let root = dir.to_string_lossy().into_owned();
            let tsconfig = format!("{root}/tsconfig.json");
            let region = tsrs_core::arena::Region::new_scratch(1 << 20);
            let _guard = region.enter();
            let fs: Arc<dyn FS> = Arc::new(bundled::wrap_fs(wrapvfs::wrap(osvfs::fs(), wrapvfs::Replacements::default())));
            let host = ConfigHost::new(Arc::clone(&fs), root.clone());
            let (parsed, cfg_diags) = tsrs_tsoptions::get_parsed_command_line_of_config_file(&tsconfig, None, None, &host, None);
            assert!(cfg_diags.is_empty(), "tsconfig parse errors: {cfg_diags:?}");
            let config = parsed.expect("parsed tsconfig");
            let comp_host = tsrs_compiler::new_compiler_host(&root, Arc::clone(&fs), &bundled::default_lib_path(), None, None, None);
            let loaders = Arc::new(tsrs_compiler::ProgramRegions::default());
            let mut opts = ProgramOptions::new(P::new(config), comp_host);
            opts.regions = Some(Arc::clone(&loaders));
            opts.checker_regions = true;
            opts.checker_diagnostic_regions = true;
            let ctx = Context::default();
            let program = tsrs_compiler::new_program(&ctx, opts).expect("tsrs program");
            program.bind_source_files();
            let mut out = Vec::new();
            for &sf in program.source_files() {
                if sf.is_declaration_file() {
                    continue;
                }
                for diag in
                    program.get_syntactic_diagnostics(&ctx, Some(sf)).into_iter().chain(program.get_semantic_diagnostics(&ctx, Some(sf)))
                {
                    if diag.file() == Some(sf) {
                        let rel = sf.file_name().strip_prefix(&root).unwrap_or(sf.file_name()).trim_start_matches('/').to_string();
                        out.push((rel, diag.code(), diag.message_text().to_owned()));
                    }
                }
            }
            let _ = program;
            drop(loaders);
            out
        })
        .unwrap()
        .join()
        .unwrap()
}

fn write_fixture(files: &[(&str, &str)]) -> TempDir {
    let dir = tempdir().unwrap();
    for (path, text) in files {
        write(dir.path(), path, text);
    }
    dir
}

fn scan(dir: &Path, extra_args: &[&str]) -> Value {
    let mut args = vec!["--fail-on", "none"];
    args.extend_from_slice(extra_args);
    let (exit, report) = json(dir, &args);
    assert_eq!(exit, 0, "slopzero failed: {report}");
    report
}

fn copy_dir_recursive(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).unwrap();
    for entry in fs::read_dir(src).unwrap() {
        let entry = entry.unwrap();
        let ty = entry.file_type().unwrap();
        let target = dst.join(entry.file_name());
        if ty.is_dir() {
            copy_dir_recursive(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), &target).unwrap();
        }
    }
}

/// Telefunc-shaped 2-direction / 4-registry wire protocol fixture:
/// - Shared prefix literals (`SERIALIZER_PREFIX_FILE`, `SERIALIZER_PREFIX_BLOB`, `SERIALIZER_PREFIX_STREAM`,
///   `SERIALIZER_PREFIX_FUNCTION`) used across BOTH `request` and `response` directions with distinct contracts.
/// - Intentionally DIFFERENT send vs receive array orders in `response`:
///   `serverTypes` orders `fileDownload`/`blobDownload` BEFORE `file`/`blob`,
///   while `clientTypes` orders `file`/`blob` BEFORE `fileDownload`/`blobDownload`.
fn telefunc_shaped_fixture() -> Vec<(&'static str, &'static str)> {
    vec![
        PKG,
        TSCONFIG,
        (
            "src/wire/constants.ts",
            "\
export const SERIALIZER_PREFIX_FILE = '!WireFile:'
export const SERIALIZER_PREFIX_BLOB = '!WireBlob:'
export const SERIALIZER_PREFIX_FILE_DOWNLOAD = '!WireFileDownload:'
export const SERIALIZER_PREFIX_BLOB_DOWNLOAD = '!WireBlobDownload:'
export const SERIALIZER_PREFIX_STREAM = '!WireStream:'
export const SERIALIZER_PREFIX_FUNCTION = '!WireFunction:'
",
        ),
        (
            "src/wire/values/types.ts",
            "\
export type TypeContract<V = unknown, R = unknown, M extends Record<string, unknown> = Record<string, unknown>> = {
  value: V
  result: R
  metadata: M
}

export type ReplacerType<C extends TypeContract = TypeContract, Context = unknown> = {
  prefix: string
  detect(value: unknown): value is C['value']
  replace(value: C['value'], context: Context): C['metadata']
}

export type StreamingReplacerType<C extends TypeContract = TypeContract, Context = unknown> = ReplacerType<C, Context> & {
  createProducer(value: C['value']): string
}

export type ReviverType<C extends TypeContract = TypeContract, Context = unknown> = {
  prefix: string
  revive(metadata: C['metadata'], context: Context): C['result']
}

export type ClientReplacerContext = { role: 'client-req-send'; nextId(): number }
export type ServerReviverContext = { role: 'server-req-read'; tag: string }
export type ServerReplacerContext = { role: 'server-res-send'; streamId(): number }
export type ClientReviverContext = { role: 'client-res-read'; channel: string }

export type FileRequestContract = TypeContract<{ kind: 'file'; name: string }, { lazyFile: string }, { index: number; name: string }>
export type BlobRequestContract = TypeContract<{ kind: 'blob'; size: number }, { lazyBlob: number }, { index: number; size: number }>
export type StreamRequestContract = TypeContract<{ kind: 'stream'; id: string }, { reqStream: string }, { id: string }>
export type FunctionRequestContract = TypeContract<{ kind: 'fn'; fnId: string }, { reqFn: string }, { fnId: string }>

export type FileResponseContract = TypeContract<{ kind: 'file'; name: string }, { pendingFile: string }, { stream: number; name: string }>
export type BlobResponseContract = TypeContract<{ kind: 'blob'; size: number }, { pendingBlob: number }, { stream: number; size: number }>
export type FileDownloadResponseContract = TypeContract<{ kind: 'file-dl'; url: string }, { fileDownload: string }, { stream: number; url: string }>
export type BlobDownloadResponseContract = TypeContract<{ kind: 'blob-dl'; url: string }, { blobDownload: string }, { stream: number; url: string }>
export type StreamResponseContract = TypeContract<{ kind: 'stream'; id: string }, { resStream: string }, { stream: number; id: string }>
export type FunctionResponseContract = TypeContract<{ kind: 'fn'; fnId: string }, { resFn: string }, { fnId: string }>
",
        ),
        // ===== Request senders (client) =====
        (
            "src/wire/values/client/request/file.ts",
            "\
import type { ClientReplacerContext, FileRequestContract, ReplacerType } from '../../types.js'
import { SERIALIZER_PREFIX_FILE } from '../../../constants.js'

export const fileReplacer: ReplacerType<FileRequestContract, ClientReplacerContext> = {
  prefix: SERIALIZER_PREFIX_FILE,
  detect: (value): value is { kind: 'file'; name: string } => typeof value === 'object' && value !== null && 'name' in value,
  replace: (value, context) => ({ index: context.nextId(), name: value.name }),
}
",
        ),
        (
            "src/wire/values/client/request/blob.ts",
            "\
import type { BlobRequestContract, ClientReplacerContext, ReplacerType } from '../../types.js'
import { SERIALIZER_PREFIX_BLOB } from '../../../constants.js'

export const blobReplacer: ReplacerType<BlobRequestContract, ClientReplacerContext> = {
  prefix: SERIALIZER_PREFIX_BLOB,
  detect: (value): value is { kind: 'blob'; size: number } => typeof value === 'object' && value !== null && 'size' in value,
  replace: (value, context) => ({ index: context.nextId(), size: value.size }),
}
",
        ),
        (
            "src/wire/values/client/request/stream.ts",
            "\
import type { ClientReplacerContext, ReplacerType, StreamRequestContract } from '../../types.js'
import { SERIALIZER_PREFIX_STREAM } from '../../../constants.js'

export const streamReplacer: ReplacerType<StreamRequestContract, ClientReplacerContext> = {
  prefix: SERIALIZER_PREFIX_STREAM,
  detect: (value): value is { kind: 'stream'; id: string } => typeof value === 'object' && value !== null && 'id' in value,
  replace: (value) => ({ id: value.id }),
}
",
        ),
        (
            "src/wire/values/client/request/function.ts",
            "\
import type { ClientReplacerContext, FunctionRequestContract, ReplacerType } from '../../types.js'
import { SERIALIZER_PREFIX_FUNCTION } from '../../../constants.js'

export const functionReplacer: ReplacerType<FunctionRequestContract, ClientReplacerContext> = {
  prefix: SERIALIZER_PREFIX_FUNCTION,
  detect: (value): value is { kind: 'fn'; fnId: string } => typeof value === 'object' && value !== null && 'fnId' in value,
  replace: (value) => ({ fnId: value.fnId }),
}
",
        ),
        (
            "src/wire/values/client/request/registry.ts",
            "\
import type { ClientReplacerContext, ReplacerType, TypeContract } from '../../types.js'
import { blobReplacer } from './blob.js'
import { fileReplacer } from './file.js'
import { functionReplacer } from './function.js'
import { streamReplacer } from './stream.js'

export const clientRequestTypes: ReplacerType<TypeContract, ClientReplacerContext>[] = [
  fileReplacer,
  blobReplacer,
  streamReplacer,
  functionReplacer,
]
",
        ),
        // ===== Request receivers (server) =====
        (
            "src/wire/values/server/request/file.ts",
            "\
import type { FileRequestContract, ReviverType, ServerReviverContext } from '../../types.js'
import { SERIALIZER_PREFIX_FILE } from '../../../constants.js'

export const fileReviver: ReviverType<FileRequestContract, ServerReviverContext> = {
  prefix: SERIALIZER_PREFIX_FILE,
  revive: (metadata, context) => ({ lazyFile: `${context.tag}:${metadata.name}:${metadata.index}` }),
}
",
        ),
        (
            "src/wire/values/server/request/blob.ts",
            "\
import type { BlobRequestContract, ReviverType, ServerReviverContext } from '../../types.js'
import { SERIALIZER_PREFIX_BLOB } from '../../../constants.js'

export const blobReviver: ReviverType<BlobRequestContract, ServerReviverContext> = {
  prefix: SERIALIZER_PREFIX_BLOB,
  revive: (metadata) => ({ lazyBlob: metadata.size + metadata.index }),
}
",
        ),
        (
            "src/wire/values/server/request/stream.ts",
            "\
import type { ReviverType, ServerReviverContext, StreamRequestContract } from '../../types.js'
import { SERIALIZER_PREFIX_STREAM } from '../../../constants.js'

export const streamReviver: ReviverType<StreamRequestContract, ServerReviverContext> = {
  prefix: SERIALIZER_PREFIX_STREAM,
  revive: (metadata, context) => ({ reqStream: `${context.tag}:${metadata.id}` }),
}
",
        ),
        (
            "src/wire/values/server/request/function.ts",
            "\
import type { FunctionRequestContract, ReviverType, ServerReviverContext } from '../../types.js'
import { SERIALIZER_PREFIX_FUNCTION } from '../../../constants.js'

export const functionReviver: ReviverType<FunctionRequestContract, ServerReviverContext> = {
  prefix: SERIALIZER_PREFIX_FUNCTION,
  revive: (metadata, context) => ({ reqFn: `${context.tag}:${metadata.fnId}` }),
}
",
        ),
        (
            "src/wire/values/server/request/registry.ts",
            "\
import { blobReviver } from './blob.js'
import { fileReviver } from './file.js'
import { functionReviver } from './function.js'
import { streamReviver } from './stream.js'

export const serverRequestTypes = [fileReviver, blobReviver, streamReviver, functionReviver]
",
        ),
        // ===== Response senders (server) =====
        (
            "src/wire/values/server/response/file.ts",
            "\
import type { FileResponseContract, ServerReplacerContext, StreamingReplacerType } from '../../types.js'
import { SERIALIZER_PREFIX_FILE } from '../../../constants.js'

export const fileReplacer: StreamingReplacerType<FileResponseContract, ServerReplacerContext> = {
  prefix: SERIALIZER_PREFIX_FILE,
  detect: (value): value is { kind: 'file'; name: string } => typeof value === 'object' && value !== null && 'name' in value,
  replace: (value, context) => ({ stream: context.streamId(), name: value.name }),
  createProducer: (value) => value.name,
}
",
        ),
        (
            "src/wire/values/server/response/blob.ts",
            "\
import type { BlobResponseContract, ServerReplacerContext, StreamingReplacerType } from '../../types.js'
import { SERIALIZER_PREFIX_BLOB } from '../../../constants.js'

export const blobReplacer: StreamingReplacerType<BlobResponseContract, ServerReplacerContext> = {
  prefix: SERIALIZER_PREFIX_BLOB,
  detect: (value): value is { kind: 'blob'; size: number } => typeof value === 'object' && value !== null && 'size' in value,
  replace: (value, context) => ({ stream: context.streamId(), size: value.size }),
  createProducer: (value) => String(value.size),
}
",
        ),
        (
            "src/wire/values/server/response/fileDownload.ts",
            "\
import type { FileDownloadResponseContract, ServerReplacerContext, StreamingReplacerType } from '../../types.js'
import { SERIALIZER_PREFIX_FILE_DOWNLOAD } from '../../../constants.js'

export const fileDownloadReplacer: StreamingReplacerType<FileDownloadResponseContract, ServerReplacerContext> = {
  prefix: SERIALIZER_PREFIX_FILE_DOWNLOAD,
  detect: (value): value is { kind: 'file-dl'; url: string } => typeof value === 'object' && value !== null && 'url' in value,
  replace: (value, context) => ({ stream: context.streamId(), url: value.url }),
  createProducer: (value) => value.url,
}
",
        ),
        (
            "src/wire/values/server/response/blobDownload.ts",
            "\
import type { BlobDownloadResponseContract, ServerReplacerContext, StreamingReplacerType } from '../../types.js'
import { SERIALIZER_PREFIX_BLOB_DOWNLOAD } from '../../../constants.js'

export const blobDownloadReplacer: StreamingReplacerType<BlobDownloadResponseContract, ServerReplacerContext> = {
  prefix: SERIALIZER_PREFIX_BLOB_DOWNLOAD,
  detect: (value): value is { kind: 'blob-dl'; url: string } => typeof value === 'object' && value !== null && 'url' in value,
  replace: (value, context) => ({ stream: context.streamId(), url: value.url }),
  createProducer: (value) => value.url,
}
",
        ),
        (
            "src/wire/values/server/response/stream.ts",
            "\
import type { ServerReplacerContext, StreamResponseContract, StreamingReplacerType } from '../../types.js'
import { SERIALIZER_PREFIX_STREAM } from '../../../constants.js'

export const streamReplacer: StreamingReplacerType<StreamResponseContract, ServerReplacerContext> = {
  prefix: SERIALIZER_PREFIX_STREAM,
  detect: (value): value is { kind: 'stream'; id: string } => typeof value === 'object' && value !== null && 'id' in value,
  replace: (value, context) => ({ stream: context.streamId(), id: value.id }),
  createProducer: (value) => value.id,
}
",
        ),
        (
            "src/wire/values/server/response/function.ts",
            "\
import type { FunctionResponseContract, ReplacerType, ServerReplacerContext } from '../../types.js'
import { SERIALIZER_PREFIX_FUNCTION } from '../../../constants.js'

export const functionReplacer: ReplacerType<FunctionResponseContract, ServerReplacerContext> = {
  prefix: SERIALIZER_PREFIX_FUNCTION,
  detect: (value): value is { kind: 'fn'; fnId: string } => typeof value === 'object' && value !== null && 'fnId' in value,
  replace: (value) => ({ fnId: value.fnId }),
}
",
        ),
        (
            "src/wire/values/server/response/registry.ts",
            "\
import { blobDownloadReplacer } from './blobDownload.js'
import { blobReplacer } from './blob.js'
import { fileDownloadReplacer } from './fileDownload.js'
import { fileReplacer } from './file.js'
import { functionReplacer } from './function.js'
import { streamReplacer } from './stream.js'

export const serverTypes = [
  streamReplacer,
  fileDownloadReplacer,
  blobDownloadReplacer,
  fileReplacer,
  blobReplacer,
  functionReplacer,
]
",
        ),
        // ===== Response receivers (client) =====
        (
            "src/wire/values/client/response/file.ts",
            "\
import type { ClientReviverContext, FileResponseContract, ReviverType } from '../../types.js'
import { SERIALIZER_PREFIX_FILE } from '../../../constants.js'

export const fileReviver: ReviverType<FileResponseContract, ClientReviverContext> = {
  prefix: SERIALIZER_PREFIX_FILE,
  revive: (metadata, context) => ({ pendingFile: `${context.channel}:${metadata.name}:${metadata.stream}` }),
}
",
        ),
        (
            "src/wire/values/client/response/blob.ts",
            "\
import type { BlobResponseContract, ClientReviverContext, ReviverType } from '../../types.js'
import { SERIALIZER_PREFIX_BLOB } from '../../../constants.js'

export const blobReviver: ReviverType<BlobResponseContract, ClientReviverContext> = {
  prefix: SERIALIZER_PREFIX_BLOB,
  revive: (metadata) => ({ pendingBlob: metadata.size + metadata.stream }),
}
",
        ),
        (
            "src/wire/values/client/response/fileDownload.ts",
            "\
import type { ClientReviverContext, FileDownloadResponseContract, ReviverType } from '../../types.js'
import { SERIALIZER_PREFIX_FILE_DOWNLOAD } from '../../../constants.js'

export const fileDownloadReviver: ReviverType<FileDownloadResponseContract, ClientReviverContext> = {
  prefix: SERIALIZER_PREFIX_FILE_DOWNLOAD,
  revive: (metadata, context) => ({ fileDownload: `${context.channel}:${metadata.url}:${metadata.stream}` }),
}
",
        ),
        (
            "src/wire/values/client/response/blobDownload.ts",
            "\
import type { BlobDownloadResponseContract, ClientReviverContext, ReviverType } from '../../types.js'
import { SERIALIZER_PREFIX_BLOB_DOWNLOAD } from '../../../constants.js'

export const blobDownloadReviver: ReviverType<BlobDownloadResponseContract, ClientReviverContext> = {
  prefix: SERIALIZER_PREFIX_BLOB_DOWNLOAD,
  revive: (metadata, context) => ({ blobDownload: `${context.channel}:${metadata.url}:${metadata.stream}` }),
}
",
        ),
        (
            "src/wire/values/client/response/stream.ts",
            "\
import type { ClientReviverContext, ReviverType, StreamResponseContract } from '../../types.js'
import { SERIALIZER_PREFIX_STREAM } from '../../../constants.js'

export const streamReviver: ReviverType<StreamResponseContract, ClientReviverContext> = {
  prefix: SERIALIZER_PREFIX_STREAM,
  revive: (metadata, context) => ({ resStream: `${context.channel}:${metadata.id}:${metadata.stream}` }),
}
",
        ),
        (
            "src/wire/values/client/response/function.ts",
            "\
import type { ClientReviverContext, FunctionResponseContract, ReviverType } from '../../types.js'
import { SERIALIZER_PREFIX_FUNCTION } from '../../../constants.js'

export const functionReviver: ReviverType<FunctionResponseContract, ClientReviverContext> = {
  prefix: SERIALIZER_PREFIX_FUNCTION,
  revive: (metadata, context) => ({ resFn: `${context.channel}:${metadata.fnId}` }),
}
",
        ),
        (
            "src/wire/values/client/response/registry.ts",
            "\
import { blobDownloadReviver } from './blobDownload.js'
import { blobReviver } from './blob.js'
import { fileDownloadReviver } from './fileDownload.js'
import { fileReviver } from './file.js'
import { functionReviver } from './function.js'
import { streamReviver } from './stream.js'

export const clientTypes = [
  streamReviver,
  fileReviver,
  blobReviver,
  fileDownloadReviver,
  blobDownloadReviver,
  functionReviver,
]
",
        ),
        (
            "src/index.ts",
            "\
import { clientRequestTypes } from './wire/values/client/request/registry.js'
import { clientTypes } from './wire/values/client/response/registry.js'
import { serverRequestTypes } from './wire/values/server/request/registry.js'
import { serverTypes } from './wire/values/server/response/registry.js'

export const registryCounts = [
  clientRequestTypes.length,
  serverRequestTypes.length,
  serverTypes.length,
  clientTypes.length,
]
",
        ),
    ]
}

#[test]
fn telefunc_shaped_two_direction_four_registry_proves_and_catches_mutations() {
    let dir = write_fixture(&telefunc_shaped_fixture());

    // Baseline compiles cleanly in TS 7.1, AND silently allows both a handler swap and a wrong prefix.
    assert_eq!(tsrs_diagnostics(dir.path()), Vec::<(String, i32, String)>::new(), "baseline must compile cleanly");
    {
        let mut_dir = tempdir().unwrap();
        copy_dir_recursive(dir.path(), mut_dir.path());
        let reg_path = mut_dir.path().join("src/wire/values/server/response/registry.ts");
        let reg_src = fs::read_to_string(&reg_path).unwrap();
        let swapped =
            reg_src.replace("  fileDownloadReplacer,\n  blobDownloadReplacer,", "  blobDownloadReplacer,\n  fileDownloadReplacer,");
        assert_ne!(swapped, reg_src);
        fs::write(&reg_path, swapped).unwrap();
        let file_path = mut_dir.path().join("src/wire/values/client/response/file.ts");
        let file_src = fs::read_to_string(&file_path).unwrap();
        let wrong_prefix = file_src.replace("SERIALIZER_PREFIX_FILE", "SERIALIZER_PREFIX_BLOB");
        fs::write(&file_path, wrong_prefix).unwrap();
        assert_eq!(
            tsrs_diagnostics(mut_dir.path()),
            Vec::<(String, i32, String)>::new(),
            "before contract rewrite, both swap and wrong prefix compile silently"
        );
    }

    // Full scan (all rules enabled): fires `unpaired-registry-contract` and Judge verifies one atomic multi-file Move.
    let report = scan(dir.path(), &[]);
    let contract_findings: Vec<&Value> =
        report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == "unpaired-registry-contract").collect();
    assert_eq!(contract_findings.len(), 1, "expected 1 unpaired-registry-contract finding, got: {report}");
    assert!(
        contract_findings[0]["message"].as_str().unwrap().contains("10 paired handlers across 4 registries"),
        "unexpected message: {}",
        contract_findings[0]["message"]
    );
    let moves = report["moves"].as_array().unwrap();
    let contract_move = moves
        .iter()
        .find(|m| m["kind"] == "clean-architecture" && m["patchId"].is_string())
        .unwrap_or_else(|| panic!("expected verified RegistryContract move, moves={moves:#?}, advice={:#?}", report["plan"]["advice"]));
    assert!(contract_move["patchId"].as_str().is_some());

    // Apply `--fix` and verify the full end-state.
    let fix_out = slopzero(dir.path(), &["--fix", "--fix-rules", "unpaired-registry-contract", "--fail-on", "none"]);
    assert_eq!(
        code(&fix_out),
        0,
        "slopzero --fix failed: {}{}",
        String::from_utf8_lossy(&fix_out.stdout),
        String::from_utf8_lossy(&fix_out.stderr)
    );

    // Re-scan with ALL rules: `unpaired-registry-contract` cleared and zero regressions introduced.
    let after_report = scan(dir.path(), &[]);
    let after_contract: Vec<&Value> =
        after_report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == "unpaired-registry-contract").collect();
    assert!(after_contract.is_empty(), "expected 0 unpaired-registry-contract findings after fix: {after_contract:#?}");
    assert_eq!(
        after_report["findings"].as_array().unwrap().len(),
        report["findings"].as_array().unwrap().len() - 1,
        "fix must introduce zero regressions across all rules: before={:#?}, after={:#?}",
        report["findings"],
        after_report["findings"]
    );

    // Verify exact order preservation (different orders in serverTypes vs clientTypes!) and type-only imports.
    let types_after = fs::read_to_string(dir.path().join("src/wire/values/types.ts")).unwrap();
    assert!(types_after.contains("import type * as P from '../constants.js'"), "{types_after}");
    assert!(types_after.contains("export type Builtins = {"), "{types_after}");
    assert!(types_after.contains("export type Sequences = {"), "{types_after}");
    assert!(types_after.contains("request: {"), "{types_after}");
    assert!(types_after.contains("response: {"), "{types_after}");

    let server_reg = fs::read_to_string(dir.path().join("src/wire/values/server/response/registry.ts")).unwrap();
    let client_reg = fs::read_to_string(dir.path().join("src/wire/values/client/response/registry.ts")).unwrap();
    assert!(
        server_reg.contains(
            "[\n  streamReplacer,\n  fileDownloadReplacer,\n  blobDownloadReplacer,\n  fileReplacer,\n  blobReplacer,\n  functionReplacer,\n] satisfies Sequences['serverTypes']"
        ),
        "serverTypes order must be preserved verbatim:\n{server_reg}"
    );
    assert!(
        client_reg.contains(
            "[\n  streamReviver,\n  fileReviver,\n  blobReviver,\n  fileDownloadReviver,\n  blobDownloadReviver,\n  functionReviver,\n] satisfies Sequences['clientTypes']"
        ),
        "clientTypes order must be preserved verbatim:\n{client_reg}"
    );

    // Fixed project compiles with 0 TS 7.1 errors.
    assert_eq!(tsrs_diagnostics(dir.path()), Vec::<(String, i32, String)>::new(), "fixed project must have 0 TS 7.1 errors");

    // Post-fix mutation proof A: swapping two handlers in serverTypes now triggers TS2322!
    {
        let mut_dir = tempdir().unwrap();
        copy_dir_recursive(dir.path(), mut_dir.path());
        let reg_path = mut_dir.path().join("src/wire/values/server/response/registry.ts");
        let reg_src = fs::read_to_string(&reg_path).unwrap();
        let swapped =
            reg_src.replace("  fileDownloadReplacer,\n  blobDownloadReplacer,", "  blobDownloadReplacer,\n  fileDownloadReplacer,");
        fs::write(&reg_path, swapped).unwrap();
        let diags = tsrs_diagnostics(mut_dir.path());
        assert!(diags.iter().any(|(_, c, _)| *c == 2322), "swapping handlers after contract synthesis must trigger TS2322, got: {diags:?}");
    }

    // Post-fix mutation proof B: putting the wrong prefix on client/response/file.ts now triggers TS2322!
    {
        let mut_dir = tempdir().unwrap();
        copy_dir_recursive(dir.path(), mut_dir.path());
        let file_path = mut_dir.path().join("src/wire/values/client/response/file.ts");
        let file_src = fs::read_to_string(&file_path).unwrap();
        let wrong_prefix = file_src.replace("SERIALIZER_PREFIX_FILE", "SERIALIZER_PREFIX_BLOB");
        fs::write(&file_path, wrong_prefix).unwrap();
        let diags = tsrs_diagnostics(mut_dir.path());
        assert!(
            diags.iter().any(|(_, c, _)| *c == 2322),
            "wrong prefix on handler after contract synthesis must trigger TS2322, got: {diags:?}"
        );
    }

    // Post-fix mutation proof C: omitting a handler from clientRequestTypes now triggers TS2322!
    {
        let mut_dir = tempdir().unwrap();
        copy_dir_recursive(dir.path(), mut_dir.path());
        let reg_path = mut_dir.path().join("src/wire/values/client/request/registry.ts");
        let reg_src = fs::read_to_string(&reg_path).unwrap();
        let omitted = reg_src.replace("  blobReplacer,\n", "");
        assert_ne!(omitted, reg_src);
        fs::write(&reg_path, omitted).unwrap();
        let diags = tsrs_diagnostics(mut_dir.path());
        assert!(
            diags.iter().any(|(_, c, _)| *c == 2322),
            "omitting a handler after contract synthesis must trigger TS2322, got: {diags:?}"
        );
    }
}

fn negative_base(constants_src: &str, types_src: &str, send_reg_src: &str, read_reg_src: &str, extra_files: &[(&str, &str)]) -> TempDir {
    let mut files: Vec<(&str, &str)> = vec![
        PKG,
        TSCONFIG,
        ("src/constants.ts", constants_src),
        ("src/types.ts", types_src),
        (
            "src/send/a.ts",
            "import type { AContract, Encoder } from '../types.js'\nimport { TAG_A } from '../constants.js'\nexport const aEncoder: Encoder<AContract> = { prefix: TAG_A, encode: (v) => String(v) }\n",
        ),
        (
            "src/send/b.ts",
            "import type { BContract, Encoder } from '../types.js'\nimport { TAG_B } from '../constants.js'\nexport const bEncoder: Encoder<BContract> = { prefix: TAG_B, encode: (v) => v }\n",
        ),
        (
            "src/send/c.ts",
            "import type { CContract, Encoder } from '../types.js'\nimport { TAG_C } from '../constants.js'\nexport const cEncoder: Encoder<CContract> = { prefix: TAG_C, encode: (v) => (v ? '1' : '0') }\n",
        ),
        (
            "src/read/a.ts",
            "import type { AContract, Decoder } from '../types.js'\nimport { TAG_A } from '../constants.js'\nexport const aDecoder: Decoder<AContract> = { prefix: TAG_A, decode: (raw) => Number(raw) }\n",
        ),
        (
            "src/read/b.ts",
            "import type { BContract, Decoder } from '../types.js'\nimport { TAG_B } from '../constants.js'\nexport const bDecoder: Decoder<BContract> = { prefix: TAG_B, decode: (raw) => raw }\n",
        ),
        (
            "src/read/c.ts",
            "import type { CContract, Decoder } from '../types.js'\nimport { TAG_C } from '../constants.js'\nexport const cDecoder: Decoder<CContract> = { prefix: TAG_C, decode: (raw) => raw === '1' }\n",
        ),
        ("src/send/registry.ts", send_reg_src),
        ("src/read/registry.ts", read_reg_src),
        (
            "src/index.ts",
            "import { encoders } from './send/registry.js'\nimport { decoders } from './read/registry.js'\nexport const total = encoders.length + decoders.length\n",
        ),
    ];
    files.extend_from_slice(extra_files);
    write_fixture(&files)
}

const STANDARD_CONSTS: &str = "export const TAG_A = '!A:'\nexport const TAG_B = '!B:'\nexport const TAG_C = '!C:'\n";
const STANDARD_TYPES: &str = "\
export type Contract<V = unknown> = { value: V }
export type Encoder<C extends Contract = Contract> = { prefix: string; encode(v: C['value']): string }
export type Decoder<C extends Contract = Contract> = { prefix: string; decode(raw: string): C['value'] }
export type AContract = Contract<number>
export type BContract = Contract<string>
export type CContract = Contract<boolean>
";

#[test]
fn negative_controls_emit_zero_findings() {
    // 1. Registry already pinned with `satisfies` tuple contract.
    {
        let dir = negative_base(
            STANDARD_CONSTS,
            STANDARD_TYPES,
            "import { aEncoder } from './a.js'\nimport { bEncoder } from './b.js'\nimport { cEncoder } from './c.js'\nexport const encoders = [aEncoder, bEncoder, cEncoder] satisfies readonly [typeof aEncoder, typeof bEncoder, typeof cEncoder]\n",
            "import { aDecoder } from './a.js'\nimport { bDecoder } from './b.js'\nimport { cDecoder } from './c.js'\nexport const decoders = [aDecoder, bDecoder, cDecoder] satisfies readonly [typeof aDecoder, typeof bDecoder, typeof cDecoder]\n",
            &[],
        );
        let report = scan(dir.path(), &["--only", "unpaired-registry-contract"]);
        assert_eq!(report["findings"].as_array().unwrap().len(), 0, "satisfies-pinned registry must have 0 findings: {report}");
    }

    // 2. Registry with fewer than 3 pairs (2 pairs).
    {
        let dir = negative_base(
            STANDARD_CONSTS,
            STANDARD_TYPES,
            "import { aEncoder } from './a.js'\nimport { bEncoder } from './b.js'\nexport const encoders = [aEncoder, bEncoder]\n",
            "import { aDecoder } from './a.js'\nimport { bDecoder } from './b.js'\nexport const decoders = [aDecoder, bDecoder]\n",
            &[],
        );
        let report = scan(dir.path(), &["--only", "unpaired-registry-contract"]);
        assert_eq!(report["findings"].as_array().unwrap().len(), 0, "< 3 pairs must have 0 findings: {report}");
    }

    // 3. Registry with dynamic spread registration (`[...extra, a, b, c]`).
    {
        let dir = negative_base(
            STANDARD_CONSTS,
            STANDARD_TYPES,
            "import { aEncoder } from './a.js'\nimport { bEncoder } from './b.js'\nimport { cEncoder } from './c.js'\nconst extra = [aEncoder]\nexport const encoders = [...extra, bEncoder, cEncoder]\n",
            "import { aDecoder } from './a.js'\nimport { bDecoder } from './b.js'\nimport { cDecoder } from './c.js'\nexport const decoders = [aDecoder, bDecoder, cDecoder]\n",
            &[],
        );
        let report = scan(dir.path(), &["--only", "unpaired-registry-contract"]);
        assert_eq!(report["findings"].as_array().unwrap().len(), 0, "spread registry must have 0 findings: {report}");
    }

    // 4. Registry with mutable prefix (`let TAG_A = ...`) or widened `const TAG_A: string = ...`.
    for consts in [
        "export let TAG_A = '!A:'\nexport const TAG_B = '!B:'\nexport const TAG_C = '!C:'\n",
        "export const TAG_A: string = '!A:'\nexport const TAG_B = '!B:'\nexport const TAG_C = '!C:'\n",
    ] {
        let dir = negative_base(
            consts,
            STANDARD_TYPES,
            "import { aEncoder } from './a.js'\nimport { bEncoder } from './b.js'\nimport { cEncoder } from './c.js'\nexport const encoders = [aEncoder, bEncoder, cEncoder]\n",
            "import { aDecoder } from './a.js'\nimport { bDecoder } from './b.js'\nimport { cDecoder } from './c.js'\nexport const decoders = [aDecoder, bDecoder, cDecoder]\n",
            &[],
        );
        let report = scan(dir.path(), &["--only", "unpaired-registry-contract"]);
        assert_eq!(report["findings"].as_array().unwrap().len(), 0, "mutable/widened prefix must have 0 findings: {report}");
    }

    // 5. Ambiguous duplicate prefixes in the same direction (two handlers share '!DUP:' and AContract -> non-unique matching).
    {
        let dir = write_fixture(&[
            PKG,
            TSCONFIG,
            ("src/constants.ts", "export const TAG_DUP = '!DUP:'\nexport const TAG_C = '!C:'\n"),
            ("src/types.ts", STANDARD_TYPES),
            (
                "src/send/a1.ts",
                "import type { AContract, Encoder } from '../types.js'\nimport { TAG_DUP } from '../constants.js'\nexport const a1Encoder: Encoder<AContract> = { prefix: TAG_DUP, encode: (v) => String(v) }\n",
            ),
            (
                "src/send/a2.ts",
                "import type { AContract, Encoder } from '../types.js'\nimport { TAG_DUP } from '../constants.js'\nexport const a2Encoder: Encoder<AContract> = { prefix: TAG_DUP, encode: (v) => String(v + 1) }\n",
            ),
            (
                "src/send/c.ts",
                "import type { CContract, Encoder } from '../types.js'\nimport { TAG_C } from '../constants.js'\nexport const cEncoder: Encoder<CContract> = { prefix: TAG_C, encode: (v) => (v ? '1' : '0') }\n",
            ),
            (
                "src/read/a1.ts",
                "import type { AContract, Decoder } from '../types.js'\nimport { TAG_DUP } from '../constants.js'\nexport const a1Decoder: Decoder<AContract> = { prefix: TAG_DUP, decode: (raw) => Number(raw) }\n",
            ),
            (
                "src/read/a2.ts",
                "import type { AContract, Decoder } from '../types.js'\nimport { TAG_DUP } from '../constants.js'\nexport const a2Decoder: Decoder<AContract> = { prefix: TAG_DUP, decode: (raw) => Number(raw) - 1 }\n",
            ),
            (
                "src/read/c.ts",
                "import type { CContract, Decoder } from '../types.js'\nimport { TAG_C } from '../constants.js'\nexport const cDecoder: Decoder<CContract> = { prefix: TAG_C, decode: (raw) => raw === '1' }\n",
            ),
            (
                "src/send/registry.ts",
                "import { a1Encoder } from './a1.js'\nimport { a2Encoder } from './a2.js'\nimport { cEncoder } from './c.js'\nexport const encoders = [a1Encoder, a2Encoder, cEncoder]\n",
            ),
            (
                "src/read/registry.ts",
                "import { a1Decoder } from './a1.js'\nimport { a2Decoder } from './a2.js'\nimport { cDecoder } from './c.js'\nexport const decoders = [a1Decoder, a2Decoder, cDecoder]\n",
            ),
            (
                "src/index.ts",
                "import { encoders } from './send/registry.js'\nimport { decoders } from './read/registry.js'\nexport const total = encoders.length + decoders.length\n",
            ),
        ]);
        let report = scan(dir.path(), &["--only", "unpaired-registry-contract"]);
        assert_eq!(report["findings"].as_array().unwrap().len(), 0, "ambiguous duplicate prefixes must have 0 findings: {report}");
    }

    // 6. Interface already literal-narrowed (`prefix: P`).
    {
        let dir = write_fixture(&[
            PKG,
            TSCONFIG,
            ("src/constants.ts", STANDARD_CONSTS),
            (
                "src/types.ts",
                "\
export type Contract<V = unknown> = { value: V }
export type Encoder<C extends Contract = Contract, P extends string = string> = { prefix: P; encode(v: C['value']): string }
export type Decoder<C extends Contract = Contract, P extends string = string> = { prefix: P; decode(raw: string): C['value'] }
export type AContract = Contract<number>
export type BContract = Contract<string>
export type CContract = Contract<boolean>
",
            ),
            (
                "src/send/a.ts",
                "import type { AContract, Encoder } from '../types.js'\nimport { TAG_A } from '../constants.js'\nexport const aEncoder: Encoder<AContract, typeof TAG_A> = { prefix: TAG_A, encode: (v) => String(v) }\n",
            ),
            (
                "src/send/b.ts",
                "import type { BContract, Encoder } from '../types.js'\nimport { TAG_B } from '../constants.js'\nexport const bEncoder: Encoder<BContract, typeof TAG_B> = { prefix: TAG_B, encode: (v) => v }\n",
            ),
            (
                "src/send/c.ts",
                "import type { CContract, Encoder } from '../types.js'\nimport { TAG_C } from '../constants.js'\nexport const cEncoder: Encoder<CContract, typeof TAG_C> = { prefix: TAG_C, encode: (v) => (v ? '1' : '0') }\n",
            ),
            (
                "src/read/a.ts",
                "import type { AContract, Decoder } from '../types.js'\nimport { TAG_A } from '../constants.js'\nexport const aDecoder: Decoder<AContract, typeof TAG_A> = { prefix: TAG_A, decode: (raw) => Number(raw) }\n",
            ),
            (
                "src/read/b.ts",
                "import type { BContract, Decoder } from '../types.js'\nimport { TAG_B } from '../constants.js'\nexport const bDecoder: Decoder<BContract, typeof TAG_B> = { prefix: TAG_B, decode: (raw) => raw }\n",
            ),
            (
                "src/read/c.ts",
                "import type { CContract, Decoder } from '../types.js'\nimport { TAG_C } from '../constants.js'\nexport const cDecoder: Decoder<CContract, typeof TAG_C> = { prefix: TAG_C, decode: (raw) => raw === '1' }\n",
            ),
            (
                "src/send/registry.ts",
                "import { aEncoder } from './a.js'\nimport { bEncoder } from './b.js'\nimport { cEncoder } from './c.js'\nexport const encoders = [aEncoder, bEncoder, cEncoder]\n",
            ),
            (
                "src/read/registry.ts",
                "import { aDecoder } from './a.js'\nimport { bDecoder } from './b.js'\nimport { cDecoder } from './c.js'\nexport const decoders = [aDecoder, bDecoder, cDecoder]\n",
            ),
            (
                "src/index.ts",
                "import { encoders } from './send/registry.js'\nimport { decoders } from './read/registry.js'\nexport const total = encoders.length + decoders.length\n",
            ),
        ]);
        let report = scan(dir.path(), &["--only", "unpaired-registry-contract"]);
        assert_eq!(report["findings"].as_array().unwrap().len(), 0, "literal-narrowed interface must have 0 findings: {report}");
    }
}
