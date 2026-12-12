import type { Scope } from './scope'

export function badge(scope: Scope): string | undefined {
  return scope === 'team' ? 'T' : scope === 'org' ? 'O' : undefined
}
