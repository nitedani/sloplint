declare function retry<T>(run: () => Promise<T>, options: { retries: number }): Promise<T>

async function fetchWithRetry(url: string) {
  for (let attempt = 0; ; attempt++) {
    try {
      return await fetch(url)
    } catch (error) {
      console.warn(error)
      if (attempt === 2) throw error
    }
  }
}

export async function load(url: string) {
  return retry(() => fetch(url), { retries: 3 })
}

export async function loadAll(urls: string[]) {
  const pages = await Promise.all(urls.map((url) => fetchWithRetry(url)))
  // ^ unbounded-concurrency
  return retry(() => fetch(pages.length > 0 ? urls[0] : '/'), { retries: 3 })
}
