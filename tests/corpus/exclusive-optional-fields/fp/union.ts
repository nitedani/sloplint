import { parseArgs } from 'node:util'

type Source = { kind: 'url'; url: string } | { kind: 'path'; path: string }

export function open(source: Source): string {
  return source.kind === 'url' ? source.url : source.path
}

export function cli(argv: string[]): string {
  const { values } = parseArgs({ args: argv, options: { url: { type: 'string' }, path: { type: 'string' } } })
  if (values.url && values.path) throw new Error('--url takes no --path')
  return values.url ?? values.path ?? ''
}
