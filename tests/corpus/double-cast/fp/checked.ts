export const modes = ['a', 'b'] as const
export const config = { port: 1 } satisfies { port: number }
export function load(raw: string) {
  const value: unknown = JSON.parse(raw)
  return typeof value === 'number' ? value : 0
}
