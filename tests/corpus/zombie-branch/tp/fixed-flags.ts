const USE_CACHE = false

export function read(key: string, store: Map<string, string>): string | undefined {
  if (USE_CACHE) {
    // ^ zombie-branch
    return store.get(key)
  }
  return undefined
}

function render(text: string, escape: boolean): string {
// ^ constant-parameter
  let out = text
  if (!escape) {
    // ^ zombie-branch
    out = `${out}!`
  }
  return out.replaceAll('<', '&lt;')
}

export const title = render('a', true)
export const body = render('b', true)
export const footer = render('c', true)
