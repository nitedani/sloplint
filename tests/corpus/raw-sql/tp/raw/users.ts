declare const prisma: {
  $queryRawUnsafe(query: string): Promise<unknown>
  $executeRawUnsafe(query: string): Promise<number>
}
declare const pool: { query(text: string, values?: unknown[]): Promise<unknown> }
declare const sql: { raw(text: string): string; unsafe(text: string): Promise<unknown> }
type Table = 'users' | 'admins'

export async function users(id: number, table: Table, order: 'asc' | 'desc') {
  const rows = await prisma.$queryRawUnsafe(`SELECT * FROM users WHERE id = ${id}`)
  // ^ raw-sql
  await prisma.$executeRawUnsafe('DELETE FROM sessions WHERE user_id = ' + id)
  // ^ raw-sql
  const found = await pool.query('SELECT * FROM ' + table + ' WHERE id = ' + id)
  // ^ raw-sql
  return [rows, found, sql.raw(`ORDER BY ${order}`), await sql.unsafe(`select * from ${table}`)]
  // ^ raw-sql raw-sql
}
