export function delay(ms: number) {
  return new Promise((resolve) => setTimeout(resolve, ms))
}

export function read(key: string, load: (key: string) => string) {
  return new Promise<string>((resolve, reject) => {
    if (key === '') return reject(new Error('empty key'))
    resolve(load(key))
  })
}
