export function formatNotFound(url: string): string {
  return `{"error":"Not found: ${url}","code":404}`
  // ^ unquoted-json-template-interpolation
}
