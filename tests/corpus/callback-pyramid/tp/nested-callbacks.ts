export function load(paths: string[], read: (path: string, done: (text: string) => void) => void) {
  return new Promise<string[]>((resolve) => {
    const texts: string[] = []
    paths.forEach((path) => {
      read(path, (text) => {
        // ^ callback-pyramid
        texts.push(text)
        if (texts.length === paths.length) resolve(texts)
      })
    })
  })
}
