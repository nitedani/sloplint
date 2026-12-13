import { readFile } from 'node:fs/promises'
import { join } from 'node:path'

export async function readSettings(cwd: string | undefined, home: string, user: boolean): Promise<string[]> {
  const files = [...(cwd !== undefined ? [join(cwd, 'local.json'), join(cwd, 'project.json')] : []), ...(user ? [join(home, 'user.json')] : [])]
  return Promise.all(files.map((file) => readFile(file, 'utf8')))
}

export async function readPushed(cwd: string, user: boolean): Promise<string[]> {
  const files: string[] = [join(cwd, 'project.json')]
  if (user) files.push(join(cwd, 'user.json'))
  return Promise.all(files.map((file) => readFile(file, 'utf8')))
}
