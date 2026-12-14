interface DriverClient {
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
  constructor(readonly input: { sql: string; params: readonly unknown[]; transactionId?: string }) {}
}

class PreparedQuery {
  private readonly raw: ExecuteStatementCommand

  constructor(
    private readonly client: DriverClient,
    sql: string,
    params: readonly unknown[],
    transactionId?: string,
  ) {
    this.raw = new ExecuteStatementCommand({ sql, params, transactionId })
  }

  execute(): Promise<{ transactionId?: string }> {
    return this.client.send(this.raw)
  }
}

class DbSession {
  constructor(
    private readonly client: DriverClient,
    private readonly database: string,
    readonly transactionId?: string,
  ) {}

  prepareQuery(sql: string, params: readonly unknown[], transactionId?: string): PreparedQuery {
    return new PreparedQuery(
      this.client,
      sql,
      params,
      transactionId,
      // ^ transaction-id-lost
    )
  }

  async transaction<T>(fn: (tx: DbSession) => Promise<T>): Promise<T> {
    const { transactionId } = await this.client.send(new BeginTransactionCommand({ database: this.database }))
    const scoped = new DbSession(this.client, this.database, transactionId)
    try {
      const result = await fn(scoped)
      await this.client.send(new CommitTransactionCommand({ database: this.database, transactionId }))
      return result
    } catch (error) {
      await this.client.send(new RollbackTransactionCommand({ database: this.database, transactionId }))
      throw error
    }
  }
}

export function insertUser(session: DbSession, name: string): Promise<{ transactionId?: string }> {
  return session.prepareQuery('INSERT INTO users(name) VALUES ($1)', [name]).execute()
}

export function runInTx(client: DriverClient, name: string): Promise<{ transactionId?: string }> {
  const root = new DbSession(client, 'app')
  return root.transaction((tx) => insertUser(tx, name))
}
