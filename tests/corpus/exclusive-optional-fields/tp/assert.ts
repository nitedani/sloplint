import assert from 'node:assert'

interface Source {
  url?: string
  path?: string
}

export function open(source: Source): string {
  assert(!(source.url && source.path), 'url and path are exclusive')
  // ^ exclusive-optional-fields
  return source.url ?? source.path ?? ''
}
