export function pingAll(urls: string[], report: (error: unknown) => void) {
  urls.forEach(async (url) => {
  // ^ misused-promise
    try {
      await fetch(url)
    } catch (error) {
      report(error)
    }
  })
}
