export function ping(urls: string[]) {
  urls.forEach(async (url) => {
  // ^ dropped-callback-promise misused-promise
    await fetch(url)
  })
}
