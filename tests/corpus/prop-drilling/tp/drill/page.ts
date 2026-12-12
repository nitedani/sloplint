import { section } from './section'

export function page(title: string, theme: string): string {
  // ^ prop-drilling
  return `<main>${title}${layout(title, theme)}</main>`
}

function layout(title: string, theme: string): string {
  return `<div>${title}</div>${section(title.length, theme)}`
}
