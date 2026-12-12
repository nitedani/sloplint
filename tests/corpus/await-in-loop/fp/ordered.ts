export async function firstOk(urls: string[], get: (url: string) => Promise<string>) {
  for (const url of urls) {
    const page = await get(url)
    if (page) return page
    // ^ boolean-coercion-trap
  }
  return undefined
}
export async function chain(steps: Array<(input: string) => Promise<string>>) {
  let value = ''
  for (const step of steps) value = await step(value)
  return value
}
