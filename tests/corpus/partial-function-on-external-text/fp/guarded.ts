export function currentTab() {
  try {
    return decodeURIComponent(location.hash.slice(1))
  } catch {
    return 'home'
  }
}

export function resolved(base: string) {
  return new URL(location.pathname, base).href
}

export function own() {
  return decodeURIComponent('%20')
}
