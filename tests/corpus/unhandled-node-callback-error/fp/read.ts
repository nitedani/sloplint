import fs from 'node:fs'

export function load(path: string, done: (error: Error | null, text?: string) => void) {
  fs.readFile(path, 'utf8', (err, text) => {
    if (err) {
      done(err)
      return
    }
    done(null, text)
  })
}
