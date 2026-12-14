interface PoolClient {
  query(sql: string): Promise<void>
  release(): void
}

interface Pool {
  connect(): Promise<PoolClient>
}

export async function copyBetween(primary: Pool, replica: Pool): Promise<void> {
  const [src, dst] = await Promise.all([primary.connect(), replica.connect()])
  // ^ promise-all-partial-resource-leak
  try {
    await src.query('SELECT 1')
    await dst.query('SELECT 1')
  } finally {
    src.release()
    dst.release()
  }
}
