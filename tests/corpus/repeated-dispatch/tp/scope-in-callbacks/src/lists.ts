import type { Scope } from './scope'

interface Saved {
  name: string
  scope: Scope
}

export function split(saved: Saved[]): [string[], string[]] {
  const mine = saved.filter(s => s.scope === 'person').map(s => s.name)
  const shared = saved.filter(s => s.scope === 'org').map(s => s.name)
  return [mine, shared]
}

export function canEdit(scope: Scope, admin: boolean): boolean {
  return scope === 'person' || (scope === 'team' && admin)
}
