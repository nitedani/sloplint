import { section } from './section'

export function page(title: string, theme: string): string {
  return `<main>${title}${section(title.length, theme)}</main>`
}

export function route(title: string, context: string): string {
  return `<main>${title}${frame(title, context)}</main>`
}

function frame(title: string, context: string): string {
  return `<div>${title}</div>${section(title.length, context)}`
}
