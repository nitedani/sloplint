import { DEFAULT_ENCODING, DEFAULT_RETRIES, DEFAULT_TIMEOUT, MAX_SIZE, MIN_SIZE, USER_AGENT } from '@acme/defaults'

export interface Options {
  timeout?: number
  retries?: number
  encoding?: string
  agent?: string
  min?: number
  max?: number
}

export function request(url: string, options?: Options) {
  const timeout = options?.timeout ?? DEFAULT_TIMEOUT
  const retries = options?.retries ?? DEFAULT_RETRIES
  const encoding = options?.encoding ?? DEFAULT_ENCODING
  const agent = options?.agent ?? USER_AGENT
  const min = options?.min ?? MIN_SIZE
  const max = options?.max ?? MAX_SIZE
  return [url, timeout, retries, encoding, agent, min, max]
}
