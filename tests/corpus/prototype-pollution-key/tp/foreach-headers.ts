export function collectHeaders(headers: Headers): Record<string, string> {
  const headerData: Record<string, string> = {}
  headers.forEach((value, key) => {
    headerData[key] = value
    // ^ prototype-pollution-key
  })
  return headerData
}
