export async function firstOk(urls: string[], get: (url: string) => Promise<string>) {
  for (const url of urls) {
    const page = await get(url)
    if (page) return page
  }
  return undefined
}
export async function chain(steps: Array<(input: string) => Promise<string>>) {
  let value = ''
  for (const step of steps) value = await step(value)
  return value
}

export async function record(path: string, lines: string[], appendLine: (file: string, line: string) => Promise<void>) {
  for (const line of lines) await appendLine(path, line)
}
