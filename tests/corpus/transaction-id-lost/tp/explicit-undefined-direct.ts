interface SqlDriver {
  begin(): Promise<string>
  commit(txToken?: string): Promise<void>
  rollback(txToken?: string): Promise<void>
  execute(req: { sql: string; txToken?: string }): Promise<number>
}

class SqlAdapter {
  private readonly txToken?: string

  constructor(
    private readonly driver: SqlDriver,
    txToken?: string,
  ) {
    this.txToken = txToken
  }

  async beginTransaction(): Promise<SqlAdapter> {
    const txToken = await this.driver.begin()
    return new SqlAdapter(this.driver, txToken)
  }

  commit(): Promise<void> {
    return this.driver.commit(this.txToken)
  }

  rollback(): Promise<void> {
    return this.driver.rollback(this.txToken)
  }

  runQuery(sql: string, txToken?: string): Promise<number> {
    return this.driver.execute({
      sql,
      txToken,
      // ^ transaction-id-lost
    })
  }
}

export async function runRawUpdate(driver: SqlDriver): Promise<number> {
  const root = new SqlAdapter(driver)
  const tx = await root.beginTransaction()
  try {
    const count = await tx.runQuery('UPDATE items SET active = false', undefined)
    await tx.commit()
    return count
  } catch (error) {
    await tx.rollback()
    throw error
  }
}
