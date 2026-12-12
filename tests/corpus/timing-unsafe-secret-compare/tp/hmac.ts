import { createHmac } from 'node:crypto'

export function verify(body: Buffer, signature: string, key: string): boolean {
  const expected = createHmac('sha256', key).update(body).digest('hex')
  return expected === signature
  // ^ timing-unsafe-secret-compare
}
