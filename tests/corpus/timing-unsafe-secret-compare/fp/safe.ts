import { createHash, createHmac, timingSafeEqual } from 'node:crypto'

export function verify(body: Buffer, signature: string, key: string): boolean {
  const expected = Buffer.from(createHmac('sha256', key).update(body).digest('hex'))
  const given = Buffer.from(signature)
  return expected.length === given.length && timingSafeEqual(expected, given)
}

export function sameContent(a: string, stored: string): boolean {
  return createHash('sha256').update(a).digest('hex') === stored
}

export function tokenNamed(token: string, secret: string): boolean {
  return token === secret
}
