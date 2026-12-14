export function matchesBaseUrl(input: string, baseUrl: string): boolean {
  const re = new RegExp('^' + baseUrl + '/v1$')
  // ^ regexp-unescaped-dynamic-input
  return re.test(input)
}
