type Section = 'overview' | 'logs' | 'metrics'

export function openNumericAndQuery(baseUrl: string, page: number, section: Section, filter: string): URL {
  const route = `${baseUrl}/${section}/${page}?q=${filter}`
  return new URL(route, 'https://example.com')
}
