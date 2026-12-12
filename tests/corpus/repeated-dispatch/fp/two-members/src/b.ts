export function bColor(mode: string): string {
  return mode === 'light' ? '#fff' : mode === 'dark' ? '#000' : 'inherit'
}

export function bBorder(mode: string): string {
  return mode === 'dark' ? '1px' : mode === 'light' ? '2px' : '0'
}
