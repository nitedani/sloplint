declare const pool: { query(text: string, values?: unknown[]): Promise<unknown> }

function run(text: string): Promise<unknown> {
  return pool.query(text)
}

export async function users(name: string) {
  const text = `SELECT * FROM users WHERE name = '${name}'`
  const found = pool.query(text)
  // ^ raw-sql
  const removed = run(`DELETE FROM users WHERE name = '${name}'`)
  // ^ raw-sql
  return Promise.all([found, removed])
}
