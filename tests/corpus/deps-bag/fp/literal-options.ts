const DEFAULT_TIMEOUT = 30_000

export interface Options {
  timeout?: number
  retries?: number
  encoding?: string
  verbose?: boolean
  headers?: Record<string, string>
  tags?: string[]
  offset?: number
}

export function request(url: string, options: Options = {}) {
  const timeout = options.timeout ?? DEFAULT_TIMEOUT
  const retries = options.retries ?? 3
  const encoding = options.encoding ?? 'utf8'
  const verbose = options.verbose ?? false
  const headers = options.headers ?? {}
  const tags = options.tags ?? []
  const offset = options.offset ?? -1
  return [url, timeout, retries, encoding, verbose, headers, tags, offset]
}
