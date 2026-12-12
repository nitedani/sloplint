import { clock, fetcher, fs, git, github, logger } from '@acme/services'

export interface SyncDeps {
  github?: typeof github
  git?: typeof git
  fs?: typeof fs
  clock?: typeof clock
  logger?: typeof logger
  fetcher?: typeof fetcher
}

export function sync(repo: string, deps: SyncDeps = {}) {
// ^ deps-bag
  const gh = deps.github ?? github
  const g = deps.git ?? git
  const files = deps.fs ?? fs
  const now = deps.clock ?? clock
  const log = deps.logger ?? logger
  const get = deps.fetcher ?? fetcher
  return [repo, gh, g, files, now, log, get]
}
