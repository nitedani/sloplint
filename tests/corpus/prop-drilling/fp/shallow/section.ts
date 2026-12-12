export function section(count: number, theme: string): string {
  return `<section>${count}</section>${card(count + 1, theme)}`
}

function card(count: number, theme: string): string {
  return `<article>${count}</article>${paint(theme)}`
}

function paint(theme: string): string {
  return theme === 'dark' ? '#000' : '#fff'
}
