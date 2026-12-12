import { connect } from './db'

export async function query(sql: string) {
  const client = await connect()
  // ^ resource-leak-on-error-path
  await client.query('BEGIN')
  const rows = await client.query(sql)
  client.release()
  return rows
}
