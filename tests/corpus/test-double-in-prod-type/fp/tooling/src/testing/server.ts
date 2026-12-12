export type ServerKind = 'real' | 'fake' | 'stub'

export interface ServerOptions {
  fake: boolean
}

export function start(options: ServerOptions): ServerKind {
  return options.fake ? 'fake' : 'real'
}
