import { readFile as read } from 'node:fs/promises'
// ^ import-alias
export const load = (path: string) => read(path, 'utf8')
