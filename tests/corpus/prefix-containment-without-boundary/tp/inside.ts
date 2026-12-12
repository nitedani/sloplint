import { resolve } from 'node:path'

export function assertInside(dir: string, file: string): string {
  const root = resolve(dir)
  const target = resolve(root, file)
  if (!target.startsWith(root)) {
    // ^ prefix-containment-without-boundary
    throw new Error(`${file} is outside ${dir}`)
  }
  return target
}
