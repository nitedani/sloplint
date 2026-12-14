mod support;

use serde_json::Value;
use support::{json, write};
use tempfile::tempdir;

const PKG_JSON: (&str, &str) = ("package.json", r#"{ "name": "tx-app", "private": true, "type": "module" }"#);

const TSCONFIG: (&str, &str) = (
    "tsconfig.json",
    r#"{
  "compilerOptions": {
    "strict": true,
    "module": "esnext",
    "moduleResolution": "bundler",
    "target": "es2022"
  }
}"#,
);

fn scan(files: &[(&str, &str)], extra_args: &[&str]) -> (tempfile::TempDir, Value) {
    let dir = tempdir().unwrap();
    for (path, text) in files {
        write(dir.path(), path, text);
    }
    let mut args = vec!["--fail-on", "none"];
    args.extend_from_slice(extra_args);
    let (code, report) = json(dir.path(), &args);
    assert_eq!(code, 0, "slopzero failed: {report}");
    (dir, report)
}

fn rule_findings<'a>(report: &'a Value, rule: &str) -> Vec<&'a Value> {
    report["findings"].as_array().into_iter().flatten().filter(|f| f["rule"].as_str() == Some(rule)).collect()
}

fn verified_patch_diffs(report: &Value) -> Vec<(String, String)> {
    let patches = report["plan"]["patches"].as_array().cloned().unwrap_or_default();
    let mut out = Vec::new();
    for mv in report["moves"].as_array().unwrap_or(&Vec::new()) {
        let Some(pid) = mv["patchId"].as_str() else { continue };
        for patch in &patches {
            if patch["id"].as_str() == Some(pid) {
                for f in patch["files"].as_array().unwrap_or(&Vec::new()) {
                    let path = f["path"].as_str().unwrap_or_default().to_string();
                    let mut diff = String::new();
                    for hunk in f["hunks"].as_array().unwrap_or(&Vec::new()) {
                        if let Some(u) = hunk.as_str() {
                            diff.push_str(u);
                            diff.push('\n');
                        }
                    }
                    out.push((path, diff));
                }
            }
        }
    }
    out
}

#[test]
fn drizzle_4d3a50e5_multi_file_session_prepare_query_and_verified_fallback_fix() {
    let pg_session = r#"export interface QuerySpec {
  sql: string
  params: unknown[]
}

export abstract class PgPreparedQuery {
  abstract execute(): Promise<unknown[]>
}

export abstract class PgSession {
  abstract prepareQuery(query: QuerySpec, fields: string[] | undefined, transactionId?: string): PgPreparedQuery
}
"#;

    let aws_session = r#"import { PgPreparedQuery, PgSession, type QuerySpec } from '../../pg-core/session'

export interface RDSDataClient {
  send(command: object): Promise<{ transactionId?: string; records?: unknown[] }>
}

export class BeginTransactionCommand {
  constructor(readonly input: { database: string }) {}
}

export class CommitTransactionCommand {
  constructor(readonly input: { database: string; transactionId?: string }) {}
}

export class RollbackTransactionCommand {
  constructor(readonly input: { database: string; transactionId?: string }) {}
}

export class ExecuteStatementCommand {
  constructor(readonly input: { sql: string; parameters: unknown[]; database: string; transactionId?: string }) {}
}

export class AwsDataApiPreparedQuery extends PgPreparedQuery {
  private rawQuery: ExecuteStatementCommand

  constructor(
    private client: RDSDataClient,
    queryString: string,
    params: unknown[],
    database: string,
    private fields: string[] | undefined,
    readonly transactionId: string | undefined,
  ) {
    super()
    this.rawQuery = new ExecuteStatementCommand({
      sql: queryString,
      parameters: params,
      database,
      transactionId,
    })
  }

  async execute(): Promise<unknown[]> {
    const result = await this.client.send(this.rawQuery)
    return this.fields ? (result.records ?? []) : []
  }
}

export class AwsDataApiSession extends PgSession {
  constructor(
    readonly client: RDSDataClient,
    private database: string,
    readonly transactionId: string | undefined,
  ) {
    super()
  }

  prepareQuery(query: QuerySpec, fields: string[] | undefined, transactionId?: string): PgPreparedQuery {
    return new AwsDataApiPreparedQuery(
      this.client,
      query.sql,
      query.params,
      this.database,
      fields,
      transactionId,
    )
  }

  execute(query: QuerySpec): Promise<unknown[]> {
    return this.prepareQuery(query, undefined, this.transactionId).execute()
  }

  async transaction<T>(callback: (tx: AwsDataApiSession) => Promise<T>): Promise<T> {
    const { transactionId } = await this.client.send(new BeginTransactionCommand({ database: this.database }))
    const session = new AwsDataApiSession(this.client, this.database, transactionId)
    try {
      const result = await callback(session)
      await this.client.send(new CommitTransactionCommand({ database: this.database, transactionId }))
      return result
    } catch (error) {
      await this.client.send(new RollbackTransactionCommand({ database: this.database, transactionId }))
      throw error
    }
  }
}
"#;

    let insert_builder = r#"import type { PgSession, QuerySpec } from '../session'

export class PgInsertBuilder {
  constructor(
    private session: PgSession,
    private query: QuerySpec,
  ) {}

  execute(): Promise<unknown[]> {
    return this.session.prepareQuery(this.query, undefined).execute()
  }
}
"#;

    let files = [
        PKG_JSON,
        TSCONFIG,
        ("src/pg-core/session.ts", pg_session),
        ("src/aws-data-api/pg/session.ts", aws_session),
        ("src/pg-core/query-builders/insert.ts", insert_builder),
    ];

    let (dir, report) = scan(&files, &["--only", "transaction-id-lost"]);
    let findings = rule_findings(&report, "transaction-id-lost");
    assert_eq!(findings.len(), 1, "expected 1 transaction-id-lost finding, got {findings:?}");
    assert_eq!(findings[0]["path"].as_str(), Some("src/aws-data-api/pg/session.ts"));
    let msg = findings[0]["message"].as_str().unwrap();
    assert!(msg.contains("AwsDataApiSession.prepareQuery"), "msg={msg}");
    assert!(msg.contains("this.transactionId"), "msg={msg}");
    assert!(msg.contains("src/pg-core/query-builders/insert.ts:"), "msg={msg}");

    let diffs = verified_patch_diffs(&report);
    assert_eq!(diffs.len(), 1, "expected 1 verified fallback move, report={report}");
    assert_eq!(diffs[0].0, "src/aws-data-api/pg/session.ts");
    assert!(
        diffs[0].1.contains("transactionId ?? this.transactionId"),
        "expected `transactionId ?? this.transactionId` in patch diff:\n{}",
        diffs[0].1
    );

    // Apply `--fix` and confirm the finding clears cleanly with zero regressions.
    let (fix_code, _) = json(dir.path(), &["--only", "transaction-id-lost", "--fix", "--fail-on", "none"]);
    assert_eq!(fix_code, 0);
    let (_, after) = json(dir.path(), &["--only", "transaction-id-lost", "--fail-on", "none"]);
    assert!(rule_findings(&after, "transaction-id-lost").is_empty(), "expected finding to clear after verified fix, got: {after}");
}

#[test]
fn drizzle_indirect_wrapper_arrow_callback_and_explicit_undefined() {
    let session = r#"export interface Client {
  send(cmd: object): Promise<{ transactionId?: string }>
}

class BeginTx {
  constructor(readonly input: { db: string }) {}
}

class CommitTx {
  constructor(readonly input: { db: string; transactionId?: string }) {}
}

class RollbackTx {
  constructor(readonly input: { db: string; transactionId?: string }) {}
}

class RunStmt {
  constructor(readonly input: { sql: string; transactionId?: string }) {}
}

export class Prepared {
  private cmd: RunStmt

  constructor(
    private client: Client,
    sql: string,
    readonly transactionId?: string,
  ) {
    this.cmd = new RunStmt({ sql, transactionId })
  }

  execute(): Promise<{ transactionId?: string }> {
    return this.client.send(this.cmd)
  }
}

export class AdapterSession {
  constructor(
    private client: Client,
    private db: string,
    readonly transactionId?: string,
  ) {}

  prepareQuery(sql: string, fields: string[] | undefined, transactionId?: string): Prepared {
    return new Prepared(this.client, sql, transactionId)
  }

  async transaction<T>(fn: (tx: AdapterSession) => Promise<T>): Promise<T> {
    const { transactionId } = await this.client.send(new BeginTx({ db: this.db }))
    const child = new AdapterSession(this.client, this.db, transactionId)
    try {
      const out = await fn(child)
      await this.client.send(new CommitTx({ db: this.db, transactionId }))
      return out
    } catch (err) {
      await this.client.send(new RollbackTx({ db: this.db, transactionId }))
      throw err
    }
  }
}
"#;

    let builder = r#"import type { AdapterSession, Prepared } from './session'

function trace<T>(_label: string, fn: () => T): T {
  return fn()
}

export class InsertOp {
  constructor(
    private session: AdapterSession,
    private sqlText: string,
  ) {}

  _prepare(name?: string): Prepared {
    return trace('prepareQuery', () => {
      return this.session.prepareQuery(this.sqlText, undefined, name)
    })
  }

  execute = (): Promise<{ transactionId?: string }> => {
    return trace('operation', () => {
      return this._prepare().execute()
    })
  }
}
"#;

    let (dir, report) =
        scan(&[PKG_JSON, TSCONFIG, ("src/session.ts", session), ("src/insert.ts", builder)], &["--only", "transaction-id-lost"]);
    let findings = rule_findings(&report, "transaction-id-lost");
    assert_eq!(findings.len(), 1, "expected 1 finding through _prepare wrapper, got {findings:?}");
    let msg = findings[0]["message"].as_str().unwrap();
    assert!(msg.contains("src/insert.ts:"), "expected wrapper caller site in msg: {msg}");

    let diffs = verified_patch_diffs(&report);
    assert_eq!(diffs.len(), 1, "expected 1 verified move, report={report}");
    assert!(diffs[0].1.contains("transactionId ?? this.transactionId"), "diff:\n{}", diffs[0].1);

    let (fix_code, _) = json(dir.path(), &["--only", "transaction-id-lost", "--fix", "--fail-on", "none"]);
    assert_eq!(fix_code, 0);
    let (_, after) = json(dir.path(), &["--only", "transaction-id-lost", "--fail-on", "none"]);
    assert!(rule_findings(&after, "transaction-id-lost").is_empty(), "after={after}");
}

#[test]
fn renamed_custom_adapter_sql_session_tx_token_prepare_stmt_and_update_builder() {
    let sql_session = r#"export interface WireDriver {
  begin(): Promise<string>
  commit(token: string | undefined): Promise<void>
  rollback(token: string | undefined): Promise<void>
  execute(payload: { sql: string; values: unknown[]; txToken?: string }): Promise<number>
}

export class PreparedStmt {
  constructor(
    private driver: WireDriver,
    private sql: string,
    private values: unknown[],
    private txToken?: string,
  ) {}

  run(): Promise<number> {
    return this.driver.execute({ sql: this.sql, values: this.values, txToken: this.txToken })
  }
}

export class SqlSession {
  private txToken: string | undefined

  constructor(
    private driver: WireDriver,
    txToken?: string,
  ) {
    this.txToken = txToken
  }

  prepareStmt(sql: string, values: unknown[], txToken?: string): PreparedStmt {
    return new PreparedStmt(this.driver, sql, values, txToken)
  }

  async withTx<T>(work: (scoped: SqlSession) => Promise<T>): Promise<T> {
    const token = await this.driver.begin()
    const scoped = new SqlSession(this.driver, token)
    try {
      const value = await work(scoped)
      await this.driver.commit(token)
      return value
    } catch (err) {
      await this.driver.rollback(token)
      throw err
    }
  }
}
"#;

    let update_builder = r#"import type { SqlSession } from '../adapter/sql-session'

export class UpdateBuilder {
  constructor(
    private session: SqlSession,
    private table: string,
  ) {}

  apply(nextStatus: string): Promise<number> {
    return this.session.prepareStmt(`UPDATE ${this.table} SET status = $1`, [nextStatus]).run()
  }
}
"#;

    let files = [PKG_JSON, TSCONFIG, ("src/adapter/sql-session.ts", sql_session), ("src/builders/update.ts", update_builder)];

    let (dir, report) = scan(&files, &["--only", "transaction-id-lost"]);
    let findings = rule_findings(&report, "transaction-id-lost");
    assert_eq!(findings.len(), 1, "expected 1 finding on renamed custom adapter, got {findings:?}");
    assert_eq!(findings[0]["path"].as_str(), Some("src/adapter/sql-session.ts"));
    let msg = findings[0]["message"].as_str().unwrap();
    assert!(msg.contains("SqlSession.prepareStmt"), "msg={msg}");
    assert!(msg.contains("this.txToken"), "msg={msg}");
    assert!(msg.contains("src/builders/update.ts:"), "msg={msg}");

    let diffs = verified_patch_diffs(&report);
    assert_eq!(diffs.len(), 1, "expected 1 verified fallback move, report={report}");
    assert!(diffs[0].1.contains("txToken ?? this.txToken"), "expected `txToken ?? this.txToken` in diff:\n{}", diffs[0].1);

    let (fix_code, _) = json(dir.path(), &["--only", "transaction-id-lost", "--fix", "--fail-on", "none"]);
    assert_eq!(fix_code, 0);
    let (_, after) = json(dir.path(), &["--only", "transaction-id-lost", "--fail-on", "none"]);
    assert!(rule_findings(&after, "transaction-id-lost").is_empty(), "after={after}");
}

#[test]
fn negative_controls_fixed_fallback_direct_this_field_and_root_non_transactional_session() {
    let controls = r#"export interface Client {
  send(cmd: object): Promise<{ transactionId?: string }>
}

class BeginTransactionCommand {
  constructor(readonly input: { database: string }) {}
}

class CommitTransactionCommand {
  constructor(readonly input: { database: string; transactionId?: string }) {}
}

class RollbackTransactionCommand {
  constructor(readonly input: { database: string; transactionId?: string }) {}
}

class ExecuteStatementCommand {
  constructor(readonly input: { sql: string; transactionId?: string }) {}
}

class PreparedQuery {
  private cmd: ExecuteStatementCommand
  constructor(
    private client: Client,
    sql: string,
    transactionId?: string,
  ) {
    this.cmd = new ExecuteStatementCommand({ sql, transactionId })
  }
  execute(): Promise<{ transactionId?: string }> {
    return this.client.send(this.cmd)
  }
}

// 1. Drizzle 6aea59b3 fixed fallback (`transactionId ?? this.transactionId`)
export class FixedFallbackSession {
  constructor(
    private client: Client,
    private database: string,
    readonly transactionId?: string,
  ) {}

  prepareQuery(sql: string, fields: string[] | undefined, transactionId?: string): PreparedQuery {
    void fields
    return new PreparedQuery(this.client, sql, transactionId ?? this.transactionId)
  }

  async transaction<T>(cb: (tx: FixedFallbackSession) => Promise<T>): Promise<T> {
    const { transactionId } = await this.client.send(new BeginTransactionCommand({ database: this.database }))
    const scoped = new FixedFallbackSession(this.client, this.database, transactionId)
    try {
      const res = await cb(scoped)
      await this.client.send(new CommitTransactionCommand({ database: this.database, transactionId }))
      return res
    } catch (e) {
      await this.client.send(new RollbackTransactionCommand({ database: this.database, transactionId }))
      throw e
    }
  }
}

// 2. Always forwards `this.transactionId` directly
export class DirectThisSession {
  constructor(
    private client: Client,
    private database: string,
    readonly transactionId?: string,
  ) {}

  prepareQuery(sql: string): PreparedQuery {
    return new PreparedQuery(this.client, sql, this.transactionId)
  }

  async transaction<T>(cb: (tx: DirectThisSession) => Promise<T>): Promise<T> {
    const { transactionId } = await this.client.send(new BeginTransactionCommand({ database: this.database }))
    const scoped = new DirectThisSession(this.client, this.database, transactionId)
    try {
      const res = await cb(scoped)
      await this.client.send(new CommitTransactionCommand({ database: this.database, transactionId }))
      return res
    } catch (e) {
      await this.client.send(new RollbackTransactionCommand({ database: this.database, transactionId }))
      throw e
    }
  }
}

// 3. Root non-transactional session (no beginTransaction / transaction)
export class RootOnlySession {
  constructor(
    private client: Client,
    readonly transactionId?: string,
  ) {}

  prepareQuery(sql: string, fields: string[] | undefined, transactionId?: string): PreparedQuery {
    void fields
    return new PreparedQuery(this.client, sql, transactionId)
  }
}

// 4. Default parameter fallback (`transactionId = this.transactionId`)
export class DefaultParamSession {
  constructor(
    private client: Client,
    private database: string,
    readonly transactionId?: string,
  ) {}

  prepareQuery(sql: string, transactionId: string | undefined = this.transactionId): PreparedQuery {
    return new PreparedQuery(this.client, sql, transactionId)
  }

  async transaction<T>(cb: (tx: DefaultParamSession) => Promise<T>): Promise<T> {
    const { transactionId } = await this.client.send(new BeginTransactionCommand({ database: this.database }))
    const scoped = new DefaultParamSession(this.client, this.database, transactionId)
    try {
      const res = await cb(scoped)
      await this.client.send(new CommitTransactionCommand({ database: this.database, transactionId }))
      return res
    } catch (e) {
      await this.client.send(new RollbackTransactionCommand({ database: this.database, transactionId }))
      throw e
    }
  }
}

export async function exerciseAll(
  fixed: FixedFallbackSession,
  direct: DirectThisSession,
  root: RootOnlySession,
  def: DefaultParamSession,
): Promise<void> {
  await fixed.prepareQuery('INSERT INTO a VALUES (1)', undefined).execute()
  await fixed.prepareQuery('INSERT INTO a VALUES (2)', undefined, undefined).execute()
  await direct.prepareQuery('INSERT INTO a VALUES (3)').execute()
  await root.prepareQuery('SELECT 1', undefined).execute()
  await def.prepareQuery('INSERT INTO a VALUES (4)').execute()
}
"#;

    let (_, report) = scan(&[PKG_JSON, TSCONFIG, ("src/controls.ts", controls)], &["--only", "transaction-id-lost"]);
    let findings = rule_findings(&report, "transaction-id-lost");
    assert!(findings.is_empty(), "expected 0 findings on negative controls, got: {findings:?}");
}

#[test]
fn private_field_shorthand_object_fix_and_statement_name_role_collision_literal() {
    let private_shorthand = r#"interface Driver {
  begin(): Promise<string>
  commit(txId?: string): Promise<void>
  rollback(txId?: string): Promise<void>
  execute(req: { sql: string; txId?: string }): Promise<number>
}

export class PrivateFieldSession {
  #txId?: string

  constructor(
    private readonly driver: Driver,
    txId?: string,
  ) {
    this.#txId = txId
  }

  async beginTransaction(): Promise<PrivateFieldSession> {
    const id = await this.driver.begin()
    return new PrivateFieldSession(this.driver, id)
  }

  commit(): Promise<void> {
    return this.driver.commit(this.#txId)
  }

  rollback(): Promise<void> {
    return this.driver.rollback(this.#txId)
  }

  execute(sql: string, txId?: string): Promise<number> {
    return this.driver.execute({ sql, txId })
  }
}

export function runWrite(session: PrivateFieldSession): Promise<number> {
  return session.execute('DELETE FROM sessions', undefined)
}
"#;

    let (dir, report) = scan(&[PKG_JSON, TSCONFIG, ("src/private-session.ts", private_shorthand)], &["--only", "transaction-id-lost"]);
    let findings = rule_findings(&report, "transaction-id-lost");
    assert_eq!(findings.len(), 1, "expected 1 finding for private-field shorthand, got {findings:?}");
    let diffs = verified_patch_diffs(&report);
    assert_eq!(diffs.len(), 1, "expected 1 verified move, report={report}");
    assert!(
        diffs[0].1.contains("txId: txId ?? this.#txId"),
        "expected shorthand expansion `txId: txId ?? this.#txId` in diff:\n{}",
        diffs[0].1
    );

    let (fix_code, _) = json(dir.path(), &["--only", "transaction-id-lost", "--fix", "--fail-on", "none"]);
    assert_eq!(fix_code, 0);
    let (_, after) = json(dir.path(), &["--only", "transaction-id-lost", "--fail-on", "none"]);
    assert!(rule_findings(&after, "transaction-id-lost").is_empty(), "after={after}");

    // Role-collision literal: statement-name parameter `name` with `name ?? this.transactionId` receiving literal `'insert-one'`.
    let role_collision = r#"interface Driver {
  begin(): Promise<string>
  commit(transactionId?: string): Promise<void>
  rollback(transactionId?: string): Promise<void>
  execute(req: { sql: string; transactionId?: string }): Promise<number>
}

export class RoleCollisionSession {
  constructor(
    private readonly driver: Driver,
    readonly transactionId?: string,
  ) {}

  async beginTransaction(): Promise<RoleCollisionSession> {
    const id = await this.driver.begin()
    return new RoleCollisionSession(this.driver, id)
  }

  commit(): Promise<void> {
    return this.driver.commit(this.transactionId)
  }

  rollback(): Promise<void> {
    return this.driver.rollback(this.transactionId)
  }

  prepareQuery(sql: string, name?: string): Promise<number> {
    return this.driver.execute({ sql, transactionId: name ?? this.transactionId })
  }
}

export function runNamed(session: RoleCollisionSession): Promise<number> {
  return session.prepareQuery('INSERT INTO t VALUES (1)', 'insert-one')
}
"#;

    let (_, rc_report) = scan(&[PKG_JSON, TSCONFIG, ("src/role-collision.ts", role_collision)], &["--only", "transaction-id-lost"]);
    let rc_findings = rule_findings(&rc_report, "transaction-id-lost");
    assert_eq!(rc_findings.len(), 1, "expected 1 role-collision finding, got {rc_findings:?}");
    let rc_msg = rc_findings[0]["message"].as_str().unwrap();
    assert!(rc_msg.contains("insert-one"), "expected literal name in message: {rc_msg}");
}
