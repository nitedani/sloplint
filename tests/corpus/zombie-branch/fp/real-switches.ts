export const DEBUG = false

export function trace(message: string): string {
  if (DEBUG) {
    // ^ unnecessary-condition
    return `[debug] ${message}`
  }
  return message
}

const VERBOSE = true
export const level = VERBOSE ? 'verbose' : 'quiet'
// ^ unnecessary-condition

function render(text: string, escape: boolean): string {
  let out = text
  if (escape) {
    out = out.replaceAll('<', '&lt;')
  }
  return out
}

export const title = render('a', true)
export const body = render('b', false)
export const footer = render('c', true)

function wrap(text: string, bold: boolean): string {
  let out = text
  if (bold) {
    out = `**${out}**`
  }
  return out
}

export const heading = wrap('h', false)
export const strong = wrap('s', false)
