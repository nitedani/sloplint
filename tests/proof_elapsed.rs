//! End-to-end and library-level proof tests for `dst-elapsed-time-drift`
//! (Exact Piecewise-Affine DST Elapsed-Time Arithmetic Prover).

mod support;

use serde_json::Value;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, json, repo, run_proof_study, write};
use tempfile::TempDir;

const EFFECT_DATETIME_HEADER: &str = r#"
export interface TimeZoneNamed {
  readonly _tag: "Named"
  readonly id: string
}

export interface Utc {
  readonly _tag: "Utc"
  readonly epochMillis: number
}

export interface Zoned {
  readonly _tag: "Zoned"
  readonly epochMillis: number
  readonly zone: TimeZoneNamed
}

export type DateTime = Utc | Zoned
export type Disambiguation = "compatible" | "earlier" | "later" | "reject"

export interface DateTimeParts {
  readonly milliseconds?: number
  readonly seconds?: number
  readonly minutes?: number
  readonly hours?: number
  readonly days?: number
  readonly weeks?: number
  readonly months?: number
  readonly years?: number
}

declare function dual<F>(arity: number, body: F): F
declare function calculateNamedOffset(probeMillis: number, adjustedMillis: number, zone: TimeZoneNamed): number

const unsafeMakeUtc = (epochMillis: number): Utc => ({ _tag: "Utc", epochMillis })
const unsafeMakeZoned = (epochMillis: number, zone: TimeZoneNamed): Zoned => ({ _tag: "Zoned", epochMillis, zone })
const toEpochMillis = (self: DateTime): number => self.epochMillis

const toDateUtc = (self: DateTime): Date => {
  if (self._tag === "Utc") {
    return new Date(self.epochMillis)
  }
  const formatter = new Intl.DateTimeFormat("en-US", {
    timeZone: self.zone.id,
    year: "numeric",
    month: "2-digit",
    day: "2-digit",
    hour: "2-digit",
    minute: "2-digit",
    second: "2-digit",
    hourCycle: "h23",
  })
  const parts = formatter.formatToParts(new Date(self.epochMillis))
  const read = (type: string): number => Number(parts.find((p) => p.type === type)?.value ?? 0)
  const date = new Date(self.epochMillis)
  date.setUTCFullYear(read("year"), read("month") - 1, read("day"))
  date.setUTCHours(read("hour"), read("minute"), read("second"), self.epochMillis % 1000)
  return date
}

const makeZonedFromAdjusted = (
  adjustedMillis: number,
  zone: TimeZoneNamed,
  disambiguation: Disambiguation = "compatible",
): Zoned => {
  const probeDelta = 86_400_000
  const offsetBefore = calculateNamedOffset(adjustedMillis - probeDelta, adjustedMillis, zone)
  const offsetAfter = calculateNamedOffset(adjustedMillis + probeDelta, adjustedMillis, zone)
  if (offsetBefore === offsetAfter) {
    return unsafeMakeZoned(adjustedMillis - offsetBefore, zone)
  }
  const isForward = offsetBefore < offsetAfter
  if (isForward) {
    const check = calculateNamedOffset(adjustedMillis - offsetAfter, adjustedMillis, zone)
    if (check === offsetAfter) {
      return unsafeMakeZoned(adjustedMillis - offsetAfter, zone)
    }
    const beforeCandidate = unsafeMakeZoned(adjustedMillis - offsetBefore, zone)
    switch (disambiguation) {
      case "compatible":
      case "later":
        return beforeCandidate
      case "earlier":
        return unsafeMakeZoned(adjustedMillis - offsetAfter, zone)
      case "reject":
        throw new RangeError("Invalid local time in DST gap")
    }
  }
  if (disambiguation === "compatible" || disambiguation === "earlier") {
    return unsafeMakeZoned(adjustedMillis - offsetBefore, zone)
  }
  return unsafeMakeZoned(adjustedMillis - offsetAfter, zone)
}

const mapEpochMillis = dual(2, (self: DateTime, f: (millis: number) => number): DateTime => {
  const millis = f(toEpochMillis(self))
  return self._tag === "Utc" ? unsafeMakeUtc(millis) : unsafeMakeZoned(millis, self.zone)
})

const mutateUtc = dual(2, (self: DateTime, f: (date: Date) => void): DateTime =>
  mapEpochMillis(self, (millis) => {
    const date = new Date(millis)
    f(date)
    return date.getTime()
  }),
)

const mutate = dual(2, (self: DateTime, f: (date: Date) => void, options?: { readonly disambiguation?: Disambiguation }): DateTime => {
  if (self._tag === "Utc") {
    return mutateUtc(self, f)
  }
  const adjusted = toDateUtc(self)
  const date = new Date(adjusted.getTime())
  f(date)
  return makeZonedFromAdjusted(date.getTime(), self.zone, options?.disambiguation ?? "compatible")
})

const addMillis = (date: Date, amount: number): void => {
  date.setTime(date.getTime() + amount)
}
"#;

const EFFECT_ADD_PARENT: &str = r#"
export const add = dual(2, (self: DateTime, parts: DateTimeParts): DateTime =>
  mutate(self, (date) => {
    if (parts.milliseconds) {
      date.setTime(date.getTime() + parts.milliseconds)
    }
    if (parts.seconds) {
      date.setTime(date.getTime() + parts.seconds * 1000)
    }
    if (parts.minutes) {
      date.setTime(date.getTime() + parts.minutes * 60 * 1000)
    }
    if (parts.hours) {
      date.setTime(date.getTime() + parts.hours * 60 * 60 * 1000)
    }
    if (parts.days) {
      date.setUTCDate(date.getUTCDate() + parts.days)
    }
    if (parts.weeks) {
      date.setUTCDate(date.getUTCDate() + parts.weeks * 7)
    }
    if (parts.months) {
      date.setUTCMonth(date.getUTCMonth() + parts.months)
    }
    if (parts.years) {
      date.setUTCFullYear(date.getUTCFullYear() + parts.years)
    }
  }),
)
"#;

const EFFECT_ADD_FIXED: &str = r#"
export const add = dual(2, (self: DateTime, parts: DateTimeParts): DateTime => {
  const shifted = mutateUtc(self, (date) => {
    if (parts.milliseconds) {
      addMillis(date, parts.milliseconds)
    }
    if (parts.seconds) {
      addMillis(date, parts.seconds * 1000)
    }
    if (parts.minutes) {
      addMillis(date, parts.minutes * 60 * 1000)
    }
    if (parts.hours) {
      addMillis(date, parts.hours * 60 * 60 * 1000)
    }
  })
  if (!parts.days && !parts.weeks && !parts.months && !parts.years) {
    return shifted
  }
  return mutate(shifted, (date) => {
    if (parts.days) {
      date.setUTCDate(date.getUTCDate() + parts.days)
    }
    if (parts.weeks) {
      date.setUTCDate(date.getUTCDate() + parts.weeks * 7)
    }
    if (parts.months) {
      date.setUTCMonth(date.getUTCMonth() + parts.months)
    }
    if (parts.years) {
      date.setUTCFullYear(date.getUTCFullYear() + parts.years)
    }
  })
})
"#;

const EFFECT_ADD_MISSING_EARLY_RETURN: &str = r#"
export const add = dual(2, (self: DateTime, parts: DateTimeParts): DateTime => {
  const shifted = mutateUtc(self, (date) => {
    if (parts.milliseconds) {
      addMillis(date, parts.milliseconds)
    }
    if (parts.seconds) {
      addMillis(date, parts.seconds * 1000)
    }
    if (parts.minutes) {
      addMillis(date, parts.minutes * 60 * 1000)
    }
    if (parts.hours) {
      addMillis(date, parts.hours * 60 * 60 * 1000)
    }
  })
  return mutate(shifted, (date) => {
    if (parts.days) {
      date.setUTCDate(date.getUTCDate() + parts.days)
    }
    if (parts.weeks) {
      date.setUTCDate(date.getUTCDate() + parts.weeks * 7)
    }
    if (parts.months) {
      date.setUTCMonth(date.getUTCMonth() + parts.months)
    }
    if (parts.years) {
      date.setUTCFullYear(date.getUTCFullYear() + parts.years)
    }
  })
})
"#;

fn make_fixture(body: &str) -> String {
    format!("{EFFECT_DATETIME_HEADER}\n{body}")
}

fn rename_all_identifiers(src: &str) -> String {
    let pairs = [
        ("makeZonedFromAdjusted", "resolveWallInstant"),
        ("calculateNamedOffset", "lookupZoneShift"),
        ("mapEpochMillis", "transformUtcMs"),
        ("mutateUtc", "editEpochDate"),
        ("mutate", "editWallDate"),
        ("addMillis", "shiftDateMs"),
        ("toDateUtc", "projectToWall"),
        ("toEpochMillis", "readUtcMs"),
        ("unsafeMakeZoned", "buildZoned"),
        ("unsafeMakeUtc", "buildUtc"),
        ("shifted", "stepped"),
        ("parts", "delta"),
        ("date", "cursor"),
        ("self", "target"),
        ("add", "advanceInstant"),
    ];
    let mut out = src.to_string();
    for (from, to) in pairs {
        out = replace_ident(&out, from, to);
    }
    out
}

fn replace_ident(src: &str, from: &str, to: &str) -> String {
    let bytes = src.as_bytes();
    let fbytes = from.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < bytes.len() {
        if i + fbytes.len() <= bytes.len() && &bytes[i..i + fbytes.len()] == fbytes {
            let prev_ok = i == 0 || !is_ident_char(bytes[i - 1]);
            let next_ok = i + fbytes.len() == bytes.len() || !is_ident_char(bytes[i + fbytes.len()]);
            if prev_ok && next_ok {
                out.push_str(to);
                i += fbytes.len();
                continue;
            }
        }
        out.push(bytes[i] as char);
        i += 1;
    }
    out
}

fn is_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'$'
}

fn first_case(report: &Value) -> &Value {
    let cases = report["cases"].as_array().expect("cases array");
    assert!(!cases.is_empty(), "expected at least 1 elapsed case: {report}");
    &cases[0]
}

#[test]
fn effect_parent_proves_exact_counts_and_default_cli_emits_witness_then_fix_is_clean() {
    // 1. Vulnerable parent: exact 3,770,010,810 / 174,182,400,504 wrong decisions across 3,793 intervals.
    let td_parent = TempDir::new().unwrap();
    write(td_parent.path(), "package.json", r#"{"name":"zoned-parent","private":true,"type":"module"}"#);
    write(td_parent.path(), "src/dateTime.ts", &make_fixture(EFFECT_ADD_PARENT));

    let parent_study = run_proof_study(td_parent.path(), "elapsed", None);
    let case = first_case(&parent_study);
    assert_eq!(case["status"], "witness", "{case}");
    let info = &case["interactive"];
    assert_eq!(info["total_decisions"], 174_182_400_504u64);
    assert_eq!(info["wrong_decisions"], 3_770_010_810u64);
    assert_eq!(info["intervals"], 3_793u64);
    assert_eq!(info["operations"], 504u64);
    assert_eq!(info["backward_elapsed_only"], 856_341_081u64);
    assert_eq!(info["backward_elapsed_plus_day"], 1_186_164_324u64);
    assert_eq!(info["forward_elapsed_only"], 553_941_081u64);
    assert_eq!(info["forward_elapsed_plus_day"], 1_173_564_324u64);
    assert_eq!(info["fixed_offset_wrong"], 0u64);
    assert_eq!(info["witness"]["start_ms"], -1);
    assert_eq!(info["witness"]["jump_ms"], -3_600_000);
    assert_eq!(info["witness"]["unit"], "milliseconds");
    assert_eq!(info["witness"]["amount"], 1);
    assert_eq!(info["witness"]["days"], 0);
    assert_eq!(info["witness"]["actual_ms"], 3_600_000);
    assert_eq!(info["witness"]["expected_ms"], 0);
    assert_eq!(info["witness"]["drift_ms"], 3_600_000);

    // Default CLI (ZERO extra flags!) automatically emits `dst-elapsed-time-drift` with the 1 ms / 3,600,000 ms witness.
    let (exit, report) = json(td_parent.path(), &["--fail-on", "none"]);
    assert_eq!(exit, 0);
    let findings: Vec<&Value> = report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == "dst-elapsed-time-drift").collect();
    assert_eq!(findings.len(), 1, "expected 1 dst-elapsed-time-drift finding: {findings:?}");
    assert_eq!(findings[0]["priority"], "P1");
    assert_eq!(findings[0]["path"], "src/dateTime.ts");
    let msg = findings[0]["message"].as_str().unwrap();
    assert!(msg.contains("3,600,000 ms"), "expected 3,600,000 ms overshoot in message: {msg}");
    assert!(msg.contains("1 ms"), "expected 1 ms witness in message: {msg}");

    // Full format roundtrip + 1 vs 4 thread determinism.
    assert_default_cli_proof_rule_roundtrip(td_parent.path(), "dst-elapsed-time-drift", None);

    // `--only` and `--ignore` filter cleanly.
    let (only_exit, only_report) = json(td_parent.path(), &["--only", "dst-elapsed-time-drift"]);
    assert_eq!(only_exit, 1);
    let only_rules: Vec<&str> = only_report["findings"].as_array().unwrap().iter().map(|f| f["rule"].as_str().unwrap()).collect();
    assert_eq!(only_rules, ["dst-elapsed-time-drift"]);
    let (_, ign_report) = json(td_parent.path(), &["--ignore", "dst-elapsed-time-drift", "--fail-on", "none"]);
    assert!(!ign_report["findings"].as_array().unwrap().iter().any(|f| f["rule"] == "dst-elapsed-time-drift"));

    // 2. Fixed head: 0 / 174,182,400,504 (`ExhaustiveWithinScope`) and 0 CLI findings!
    let td_fix = TempDir::new().unwrap();
    write(td_fix.path(), "package.json", r#"{"name":"zoned-fix","private":true,"type":"module"}"#);
    write(td_fix.path(), "src/dateTime.ts", &make_fixture(EFFECT_ADD_FIXED));

    let fix_study = run_proof_study(td_fix.path(), "elapsed", None);
    let fix_case = first_case(&fix_study);
    assert_eq!(fix_case["status"], "exhaustive_within_scope", "{fix_case}");
    assert_eq!(fix_case["interactive"]["total_decisions"], 174_182_400_504u64);
    assert_eq!(fix_case["interactive"]["wrong_decisions"], 0u64);
    assert_eq!(fix_case["interactive"]["intervals"], 3_793u64);

    let (_, fix_findings) = default_cli_proof_findings(td_fix.path(), "dst-elapsed-time-drift", None);
    assert!(fix_findings.is_empty(), "fixed code must emit 0 dst-elapsed-time-drift findings: {fix_findings:?}");

    // 3. Base-to-head `--diff` proof records exact 3,770,010,810 -> 0 resolution.
    let td_git = repo(&[
        ("package.json", r#"{"name":"zoned-diff","private":true,"type":"module"}"#),
        ("src/dateTime.ts", &make_fixture(EFFECT_ADD_PARENT)),
    ]);
    write(td_git.path(), "src/dateTime.ts", &make_fixture(EFFECT_ADD_FIXED));
    commit(td_git.path(), "apply elapsed units on UTC epoch first");
    let diff_study = run_proof_study(td_git.path(), "elapsed", Some("main..HEAD"));
    let diff_case = first_case(&diff_study);
    assert_eq!(diff_case["status"], "exhaustive_within_scope");
    let obs = diff_case["observations"].as_array().unwrap();
    assert!(obs.iter().any(|o| o.as_str().unwrap_or("").contains("3,770,010,810 -> 0")), "expected diff delta in observations: {obs:?}");
}

#[test]
fn constant_spelling_mutation_missing_early_return_and_rename_invariance() {
    // 1. Constant spelling `3600000` stays clean (0 wrong decisions, 0 CLI findings).
    let spelled = make_fixture(&EFFECT_ADD_FIXED.replace("parts.hours * 60 * 60 * 1000", "parts.hours * 3600000"));
    let td_spelled = TempDir::new().unwrap();
    write(td_spelled.path(), "package.json", r#"{"name":"zoned-const","private":true,"type":"module"}"#);
    write(td_spelled.path(), "src/dateTime.ts", &spelled);
    let spelled_study = run_proof_study(td_spelled.path(), "elapsed", None);
    let spelled_case = first_case(&spelled_study);
    assert_eq!(spelled_case["status"], "exhaustive_within_scope", "{spelled_case}");
    assert_eq!(spelled_case["interactive"]["wrong_decisions"], 0u64);
    let (_, spelled_cli) = default_cli_proof_findings(td_spelled.path(), "dst-elapsed-time-drift", None);
    assert!(spelled_cli.is_empty(), "{spelled_cli:?}");

    // 2. Minute-for-hour multiplier mutation (`parts.hours * 60 * 1000`): breaks 43,545,600,126 decisions (6,220,800,018 fixed-offset)!
    let broken_mult = make_fixture(&EFFECT_ADD_FIXED.replace("parts.hours * 60 * 60 * 1000", "parts.hours * 60 * 1000"));
    let td_mult = TempDir::new().unwrap();
    write(td_mult.path(), "package.json", r#"{"name":"zoned-mult","private":true,"type":"module"}"#);
    write(td_mult.path(), "src/dateTime.ts", &broken_mult);
    let mult_study = run_proof_study(td_mult.path(), "elapsed", None);
    let mult_case = first_case(&mult_study);
    assert_eq!(mult_case["status"], "witness", "{mult_case}");
    assert_eq!(mult_case["interactive"]["wrong_decisions"], 43_545_600_126u64);
    assert_eq!(mult_case["interactive"]["fixed_offset_wrong"], 6_220_800_018u64);
    let (mult_exit, mult_cli) = default_cli_proof_findings(td_mult.path(), "dst-elapsed-time-drift", None);
    assert_eq!(mult_exit, 1);
    assert_eq!(mult_cli.len(), 1, "{mult_cli:?}");

    // 3. Missing early return on fix (unconditional wall-clock round-trip inside a repeated hour).
    let td_no_early = TempDir::new().unwrap();
    write(td_no_early.path(), "package.json", r#"{"name":"zoned-no-early","private":true,"type":"module"}"#);
    write(td_no_early.path(), "src/dateTime.ts", &make_fixture(EFFECT_ADD_MISSING_EARLY_RETURN));
    let no_early_study = run_proof_study(td_no_early.path(), "elapsed", None);
    let no_early_case = first_case(&no_early_study);
    assert_eq!(no_early_case["status"], "witness", "{no_early_case}");
    assert_eq!(no_early_case["interactive"]["fixed_offset_wrong"], 0u64);
    assert_eq!(no_early_case["interactive"]["witness"]["drift_ms"], -3_600_000);
    let (_, no_early_cli) = default_cli_proof_findings(td_no_early.path(), "dst-elapsed-time-drift", None);
    assert_eq!(no_early_cli.len(), 1, "{no_early_cli:?}");

    // 4. Rename invariance: renamed file + every internal identifier preserves exact verdict on both parent and fix!
    let td_ren_parent = TempDir::new().unwrap();
    write(td_ren_parent.path(), "package.json", r#"{"name":"renamed-parent","private":true,"type":"module"}"#);
    write(td_ren_parent.path(), "src/clock_shift.ts", &rename_all_identifiers(&make_fixture(EFFECT_ADD_PARENT)));
    let ren_parent_study = run_proof_study(td_ren_parent.path(), "elapsed", None);
    let ren_parent_case = first_case(&ren_parent_study);
    assert_eq!(ren_parent_case["status"], "witness", "{ren_parent_case}");
    assert_eq!(ren_parent_case["interactive"]["wrong_decisions"], 3_770_010_810u64);
    let (_, ren_parent_cli) = default_cli_proof_findings(td_ren_parent.path(), "dst-elapsed-time-drift", None);
    assert_eq!(ren_parent_cli.len(), 1, "{ren_parent_cli:?}");
    assert_eq!(ren_parent_cli[0]["path"], "src/clock_shift.ts");

    let td_ren_fix = TempDir::new().unwrap();
    write(td_ren_fix.path(), "package.json", r#"{"name":"renamed-fix","private":true,"type":"module"}"#);
    write(td_ren_fix.path(), "src/clock_shift.ts", &rename_all_identifiers(&make_fixture(EFFECT_ADD_FIXED)));
    let ren_fix_study = run_proof_study(td_ren_fix.path(), "elapsed", None);
    let ren_fix_case = first_case(&ren_fix_study);
    assert_eq!(ren_fix_case["status"], "exhaustive_within_scope", "{ren_fix_case}");
    assert_eq!(ren_fix_case["interactive"]["wrong_decisions"], 0u64);
    let (_, ren_fix_cli) = default_cli_proof_findings(td_ren_fix.path(), "dst-elapsed-time-drift", None);
    assert!(ren_fix_cli.is_empty(), "{ren_fix_cli:?}");
}

#[test]
fn soundness_blockers_emit_unknown_with_zero_cli_findings_and_plain_dates_are_silent() {
    // 1. Custom non-Gregorian calendar in DateTimeFormat -> Unknown + 0 CLI findings.
    let custom_cal = make_fixture(EFFECT_ADD_PARENT).replace(r#"hourCycle: "h23","#, r#"hourCycle: "h23", calendar: "hebrew","#);
    let td_cal = TempDir::new().unwrap();
    write(td_cal.path(), "package.json", r#"{"name":"custom-cal","private":true,"type":"module"}"#);
    write(td_cal.path(), "src/dateTime.ts", &custom_cal);
    let cal_study = run_proof_study(td_cal.path(), "elapsed", None);
    let cal_case = first_case(&cal_study);
    assert_eq!(cal_case["status"], "unknown", "{cal_case}");
    assert!(cal_case["unknown_reason"].as_str().unwrap_or("").contains("calendar"), "{cal_case}");
    let (_, cal_cli) = default_cli_proof_findings(td_cal.path(), "dst-elapsed-time-drift", None);
    assert!(cal_cli.is_empty(), "Unknown must emit 0 CLI findings: {cal_cli:?}");

    // 2. Fractional clipping (`Math.floor`) -> Unknown + 0 CLI findings.
    let frac_clip = make_fixture(&EFFECT_ADD_PARENT.replace("parts.hours * 60 * 60 * 1000", "Math.floor(parts.hours) * 60 * 60 * 1000"));
    let td_frac = TempDir::new().unwrap();
    write(td_frac.path(), "package.json", r#"{"name":"frac-clip","private":true,"type":"module"}"#);
    write(td_frac.path(), "src/dateTime.ts", &frac_clip);
    let frac_study = run_proof_study(td_frac.path(), "elapsed", None);
    let frac_case = first_case(&frac_study);
    assert_eq!(frac_case["status"], "unknown", "{frac_case}");
    assert!(frac_case["unknown_reason"].as_str().unwrap_or("").contains("fractional"), "{frac_case}");
    let (_, frac_cli) = default_cli_proof_findings(td_frac.path(), "dst-elapsed-time-drift", None);
    assert!(frac_cli.is_empty(), "{frac_cli:?}");

    // 3. Formatter string fallback (`Date.parse(d.toLocaleString(...))`) -> Unknown + 0 CLI findings.
    let formatter_fb = r#"
export interface Zoned { readonly epochMillis: number; readonly zone: { readonly id: string } }
declare function calculateNamedOffset(a: number, b: number, z: { readonly id: string }): number
const toWall = (self: Zoned): Date => new Date(new Date(self.epochMillis).toLocaleString("en-US", { timeZone: self.zone.id }))
const fromWall = (ms: number, zone: { readonly id: string }, disambiguation = "compatible"): Zoned => {
  const ob = calculateNamedOffset(ms - 86400000, ms, zone)
  const oa = calculateNamedOffset(ms + 86400000, ms, zone)
  if (ob === oa) return { epochMillis: ms - ob, zone }
  return { epochMillis: disambiguation === "compatible" ? ms - ob : ms - oa, zone }
}
const wrapWall = (self: Zoned, f: (d: Date) => void): Zoned => {
  const d = toWall(self)
  f(d)
  return fromWall(d.getTime(), self.zone, "compatible")
}
export function shift(self: Zoned, parts: { hours?: number; days?: number }): Zoned {
  return wrapWall(self, (date) => {
    if (parts.hours) date.setTime(date.getTime() + parts.hours * 3600000)
    if (parts.days) date.setUTCDate(date.getUTCDate() + parts.days)
  })
}
"#;
    let td_fb = TempDir::new().unwrap();
    write(td_fb.path(), "package.json", r#"{"name":"formatter-fb","private":true,"type":"module"}"#);
    write(td_fb.path(), "src/dateTime.ts", formatter_fb);
    let fb_study = run_proof_study(td_fb.path(), "elapsed", None);
    let fb_case = first_case(&fb_study);
    assert_eq!(fb_case["status"], "unknown", "{fb_case}");
    assert!(fb_case["unknown_reason"].as_str().unwrap_or("").contains("formatter"), "{fb_case}");
    let (_, fb_cli) = default_cli_proof_findings(td_fb.path(), "dst-elapsed-time-drift", None);
    assert!(fb_cli.is_empty(), "{fb_cli:?}");

    // 4. Plain non-zoned Date arithmetic produces 0 cases and 0 CLI findings.
    let plain_date = r#"
export function addHoursUtc(d: Date, hours: number): Date {
  const copy = new Date(d.getTime())
  copy.setTime(copy.getTime() + hours * 3_600_000)
  return copy
}
"#;
    let td_plain = TempDir::new().unwrap();
    write(td_plain.path(), "package.json", r#"{"name":"plain-date","private":true,"type":"module"}"#);
    write(td_plain.path(), "src/plain.ts", plain_date);
    let plain_study = run_proof_study(td_plain.path(), "elapsed", None);
    assert!(plain_study["cases"].as_array().unwrap().is_empty(), "{plain_study}");
    let (_, plain_cli) = default_cli_proof_findings(td_plain.path(), "dst-elapsed-time-drift", None);
    assert!(plain_cli.is_empty(), "{plain_cli:?}");
}
