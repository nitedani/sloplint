export function openLog(segment: string): void {
  const nextUrl = `/logs/${segment}`
  history.pushState(null, '', nextUrl)
  // ^ url-dot-segment-route-collapse
}
