interface DriverClient {
  send(cmd: object): Promise<number>
}

class ExecuteStatementCommand {
  constructor(readonly input: { sql: string; params: readonly unknown[]; traceId?: string }) {}
}

class PreparedQuery {
  private readonly raw: ExecuteStatementCommand

  constructor(
    private readonly client: DriverClient,
    sql: string,
    params: readonly unknown[],
    traceId?: string,
  ) {
    this.raw = new ExecuteStatementCommand({ sql, params, traceId })
  }

  execute(): Promise<number> {
    return this.client.send(this.raw)
  }
}

class RootOnlySession {
  constructor(
    private readonly client: DriverClient,
    readonly traceId?: string,
  ) {}

  prepareQuery(sql: string, params: readonly unknown[], traceId?: string): PreparedQuery {
    return new PreparedQuery(this.client, sql, params, traceId)
  }
}

export function selectUsers(client: DriverClient): Promise<number> {
  const session = new RootOnlySession(client, 'req-1')
  return session.prepareQuery('SELECT * FROM users', []).execute()
}
