import { createCipheriv, randomBytes } from 'node:crypto'
import type { ServerResponse } from 'node:http'

export function encrypt(key: Buffer, text: string): Buffer {
  const iv = randomBytes(12)
  const cipher = createCipheriv('aes-256-gcm', key, iv)
  return Buffer.concat([iv, cipher.update(text), cipher.final()])
}

export function startSession(res: ServerResponse): void {
  res.setHeader('Set-Cookie', `session=${randomBytes(16).toString('hex')}; HttpOnly`)
  res.setHeader('X-Request-Id', String(Math.random()))
}

export function verifyOptions() {
  return { algorithms: ['HS256'] }
}
