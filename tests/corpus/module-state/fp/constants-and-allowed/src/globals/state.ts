const pages = new Map<string, string>()

export function remember(url: string, page: string) {
  pages.set(url, page)
}
