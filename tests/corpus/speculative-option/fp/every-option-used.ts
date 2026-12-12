function connect(url: string, { retries = 3, timeout = 1000 }: { retries?: number; timeout?: number }): string {
  return `${url}?retries=${retries}&timeout=${timeout}`
}

export const primary = connect('a', { retries: 5 })
export const replica = connect('b', { timeout: 10 })

function open(url: string, { mode = 'r' }: { mode?: string }): string {
  return `${url}:${mode}`
}

const defaults = { mode: 'w' }
export const log = open('log', { ...defaults })
export const data = open('data', {})

export function exported(url: string, { secure = true }: { secure?: boolean }): string {
  return secure ? `https://${url}` : `http://${url}`
}
export const site = exported('example.com', {})
export const other = exported('example.org', {})
