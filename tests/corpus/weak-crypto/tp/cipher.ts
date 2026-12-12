import { createCipheriv } from 'node:crypto'

export function encrypt(key: Buffer, text: string): Buffer {
  const iv = Buffer.from('0000000000000000')
  const ecb = createCipheriv('aes-128-ecb', key, null)
  // ^ weak-crypto
  const fixed = createCipheriv('aes-256-cbc', key, iv)
  // ^ weak-crypto
  return Buffer.concat([ecb.update(text), fixed.update(text)])
}
