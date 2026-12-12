import { connect } from './db'

export async function released(sql: string) {
  const client = await connect()
  try {
    return await client.query(sql)
  } finally {
    client.release()
  }
}

export async function rethrown(sql: string) {
  const client = await connect()
  try {
    await client.query(sql)
  } catch (error) {
    client.release()
    throw error
  }
  client.release()
}

export async function handedOut() {
  const client = await connect()
  await client.query('SET search_path TO app')
  return client
}

export async function neverReleased(sql: string) {
  const client = await connect()
  return await client.query(sql)
}
