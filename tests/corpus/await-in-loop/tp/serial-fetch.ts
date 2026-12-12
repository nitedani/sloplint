export async function fetchAll(urls: string[], get: (url: string) => Promise<string>) {
  const pages: string[] = []
  for (const url of urls) {
    pages.push(await get(url))
    // ^ await-in-loop
  }
  return pages
}
