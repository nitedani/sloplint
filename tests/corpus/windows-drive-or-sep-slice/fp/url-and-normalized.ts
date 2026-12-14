import { join } from 'node:path'

interface PathParts {
  dir: string
  file: string
}

export function routeSegments(pathname: string, parts: PathParts): string[] {
  const normalized = join(parts.dir, parts.file).replaceAll('\\', '/')
  return [...pathname.split('/'), ...normalized.split('/')]
}
