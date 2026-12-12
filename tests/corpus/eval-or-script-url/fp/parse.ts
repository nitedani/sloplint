export function readHash(): unknown {
  return JSON.parse(decodeURIComponentSafe(location.hash.slice(1)))
}

function decodeURIComponentSafe(text: string): string {
  try {
    return decodeURIComponent(text)
  } catch {
    return ''
  }
}
