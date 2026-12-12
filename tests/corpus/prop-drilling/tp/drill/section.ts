export function section(count: number, theme: string): string {
  return `<section>${count}</section>${card(count + 1, theme)}`
}

function card(count: number, theme: string): string {
  return `<article>${count}</article>${button(count * 2, theme)}`
}

function button(count: number, theme: string): string {
  return `<button>${count}</button>${paint(theme)}`
}

function paint(theme: string): string {
  return theme === 'dark' ? '#000' : '#fff'
}
