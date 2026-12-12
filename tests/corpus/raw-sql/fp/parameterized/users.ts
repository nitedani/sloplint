declare const prisma: {
  $queryRaw(strings: TemplateStringsArray, ...values: unknown[]): Promise<unknown>
  $executeRawUnsafe(query: string, ...values: unknown[]): Promise<number>
}
declare function sql(strings: TemplateStringsArray, ...values: unknown[]): string
declare const pool: { query(text: string, values?: unknown[]): Promise<unknown> }
declare const log: { query(text: string): void }

export async function users(id: number, name: string) {
  const rows = await prisma.$queryRaw`SELECT * FROM users WHERE id = ${id}`
  const filter = sql`WHERE name = ${name}`
  await prisma.$executeRawUnsafe('DELETE FROM sessions WHERE user_id = $1', id)
  const found = await pool.query('SELECT * FROM users WHERE name = $1', [name])
  log.query(`searched for ${name}`)
  const columns = 'id, name'
  const names = [name]
  const listed = await pool.query(`SELECT ${columns} FROM users WHERE name IN (${names.map(() => '?').join(', ')}) AND active = ?`, [...names, true])
  return [rows, filter, found, listed]
}
