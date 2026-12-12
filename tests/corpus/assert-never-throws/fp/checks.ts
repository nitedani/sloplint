function fail(message: string): never {
  throw new Error(message)
}

function check(n: number) {
  if (n <= 0) fail(`expected a positive number, got ${n}`)
}

export function assertPositive(n: number) {
  check(n)
}

export function assertWarning(ok: boolean, message: string) {
  if (!ok) console.warn(message)
}

export function assertNotDetached(data: Uint8Array): void {
  if (data.byteLength === 0) new Uint8Array(data)
}
