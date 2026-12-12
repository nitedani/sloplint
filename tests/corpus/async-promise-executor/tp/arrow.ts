export function load(read: () => Promise<string>): Promise<string> {
  return new Promise(async (resolve) => {
  // ^ async-promise-executor
    const text = await read()
    resolve(text)
  })
}
