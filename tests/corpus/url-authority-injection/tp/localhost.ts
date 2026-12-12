export function toRequest(path: string, method: string): Request {
  return new Request('http://localhost' + path, { method })
  // ^ url-authority-injection
}
