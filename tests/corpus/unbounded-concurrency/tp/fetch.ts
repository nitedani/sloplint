export async function loadAll(urls: string[]): Promise<string[]> {
  return Promise.all(
  // ^ unbounded-concurrency
    urls.map(async (url) => {
      const response = await fetch(url)
      return response.text()
    }),
  )
}
