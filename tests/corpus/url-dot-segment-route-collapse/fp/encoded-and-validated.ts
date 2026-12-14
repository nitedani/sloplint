export function openEncodedLog(segment: string): void {
  history.pushState(null, '', `/logs/${encodeURIComponent(segment)}`)
}

export function openValidatedLog(segment: string, origin: string): URL {
  if (segment === '.' || segment === '..' || segment.includes('/')) {
    throw new Error('invalid log segment')
  }
  return new URL(`/logs/${segment}`, origin)
}
