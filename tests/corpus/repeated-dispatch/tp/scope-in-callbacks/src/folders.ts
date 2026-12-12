import type { Scope } from './scope'

export function folderOf(scope: Scope, home: string): string {
  if (scope === 'person') return `${home}/me`
  if (scope === 'team') return `${home}/team`
  return `${home}/shared`
}
