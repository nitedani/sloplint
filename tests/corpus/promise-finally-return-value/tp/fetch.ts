export function withDefault(request: Promise<string>, fallback: string) {
  return request.finally(() => fallback)
  // ^ promise-finally-return-value
}
