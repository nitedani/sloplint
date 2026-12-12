let loaded = false
// ^ module-state
const pages = new Map<string, string>()
// ^ module-state
export const seen: string[] = []
// ^ module-state
const flags: Record<string, boolean> = {}
// ^ module-state

export function load(url: string, page: string) {
  loaded = true
  pages.set(url, page)
  seen.push(url)
  flags[url] = loaded
}
