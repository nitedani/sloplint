const DEFAULTS = { retries: 3, tags: ['base'] }

export function withTag(options: { retries: number; tags: string[] } | undefined, tag: string) {
  const config = { ...(options ?? DEFAULTS) }
  config.tags = [...config.tags, tag]
  return config
}

export function tags(extra: string) {
  const list = [...DEFAULTS.tags]
  list.push(extra)
  return list
}
