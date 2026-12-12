export function aColor(mode: string): string {
  return mode === 'light' ? '#fff' : mode === 'dark' ? '#000' : 'inherit'
}

export function aBorder(mode: string): string {
  return mode === 'dark' ? '1px' : mode === 'light' ? '2px' : '0'
}
