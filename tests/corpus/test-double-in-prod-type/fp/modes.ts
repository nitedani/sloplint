export type Mode = 'development' | 'production' | 'test'

type Backend = 'http' | 'fake'

export function backendFor(mode: Mode): Backend {
  return mode === 'production' ? 'http' : 'fake'
}
