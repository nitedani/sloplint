import fs from 'node:fs'

export function load(path: string, done: (text: string) => void) {
  fs.readFile(path, 'utf8', (err, text) => done(text))
  // ^ unhandled-node-callback-error
}
