function readLabel(raw: string): string | null {
  if (raw.startsWith('#')) return null
  if (raw.trim() === '-') return ''
  return raw.trim()
}

export function title(raw: string) {
  const label = readLabel(raw)
  if (!label) {
    // ^ meaningful-falsy-conflation
    return 'untitled'
  }
  return label.toUpperCase()
}
