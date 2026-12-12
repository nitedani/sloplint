import type { ClientOptions } from './client'

export function send(options: ClientOptions, body: string) {
  if (options.mock) {
    return { ok: true, body }
  }
  return fetch(options.url, { method: 'POST', body })
}
