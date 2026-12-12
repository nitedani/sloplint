export function load(raw: string): { port: number } {
  const value: unknown = JSON.parse(raw)
  if (typeof value === 'object' && value !== null && 'port' in value && typeof value.port === 'number') return { port: value.port }
  throw new Error(`no port in ${raw}`)
}
