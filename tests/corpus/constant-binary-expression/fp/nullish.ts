export function label(name: string | undefined, count: number | null): string {
  const shown = name ?? 'anonymous'
  const total = count ?? 0
  return `${shown} ${total}`
}
