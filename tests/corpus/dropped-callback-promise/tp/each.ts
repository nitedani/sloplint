export function ping(urls: string[]) {
  urls.forEach(async (url) => {
  // ^ dropped-callback-promise misused-promise unread-response-body-leak
    await fetch(url)
  })
}
