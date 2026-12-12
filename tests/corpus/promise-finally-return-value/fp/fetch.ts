export function tracked(request: Promise<string>, done: () => void) {
  return request.finally(() => done())
}
