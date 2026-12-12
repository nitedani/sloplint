import { clock, fetcher, fs, git, github, logger } from '@acme/services'

interface Deps {
  github?: typeof github
  git?: typeof git
  fs?: typeof fs
  clock?: typeof clock
  logger?: typeof logger
  fetcher?: typeof fetcher
}

function sync(repo: string, deps: Deps = {}) {
  return [repo, deps.github ?? github, deps.git ?? git, deps.fs ?? fs, deps.clock ?? clock, deps.logger ?? logger, deps.fetcher ?? fetcher]
}

test('sync', () => {
  expect(sync('r')).toHaveLength(7)
})
