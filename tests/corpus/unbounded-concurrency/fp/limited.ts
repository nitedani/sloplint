declare function pLimit(n: number): <T>(task: () => Promise<T>) => Promise<T>

const limit = pLimit(4)

export async function loadAll(urls: string[]): Promise<Response[]> {
  return Promise.all(urls.map((url) => limit(() => fetch(url))))
}
