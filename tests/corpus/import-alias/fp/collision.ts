import { readFile } from 'node:fs/promises'
import { readFile as readFileCallback } from 'node:fs'
export const load = (path: string) => readFile(path, 'utf8')
export const loadLater = (path: string, done: (error: unknown) => void) => readFileCallback(path, done)
