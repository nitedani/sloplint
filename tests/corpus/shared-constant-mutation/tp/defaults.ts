const DEFAULTS = { retries: 3, tags: ['base'] }

export function withTag(options: { retries: number; tags: string[] } | undefined, tag: string) {
  const config = options ?? DEFAULTS
  config.tags.push(tag)
  // ^ shared-constant-mutation param-mutation
  return config
}
