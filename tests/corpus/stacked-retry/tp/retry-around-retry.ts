declare function retry<T>(run: () => Promise<T>, options: { retries: number }): Promise<T>

async function fetchWithRetry(url: string) {
// ^ near-duplicate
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
// ^ stacked-retry
  return retry(() => fetchWithRetry(url), { retries: 3 })
}

export async function poll(url: string) {
// ^ stacked-retry
  for (let attempt = 0; ; attempt++) {
    try {
      return await fetchWithRetry(url)
    } catch (error) {
      console.warn(error)
      if (attempt === 5) throw error
    }
  }
}
