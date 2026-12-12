import type { ClientOptions } from './client'

export function send(options: ClientOptions, body: string) {
  return fetch(options.url, { method: 'POST', body, headers: { 'x-mock': String(options.mock) } })
}
