import { cache, clock, mailer, queue, store, tracer } from '@acme/services'

interface Deps {
  cache?: typeof cache
  clock?: typeof clock
  mailer?: typeof mailer
  queue?: typeof queue
  store?: typeof store
  tracer?: typeof tracer
  retries?: number
}

export function deliver(id: string, { cache: c = cache, clock: t = clock, mailer: m = mailer, queue: q = queue, store: s = store, tracer: r = tracer, retries = 3 }: Deps = {}) {
// ^ deps-bag
  return [id, c, t, m, q, s, r, retries]
}
