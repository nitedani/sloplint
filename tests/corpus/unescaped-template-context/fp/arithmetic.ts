import { readFileSync } from 'node:fs'

export function ring(file: string): string {
  const board = JSON.parse(readFileSync(file, 'utf8'))
  return `<rect x="${board.rect.x - 3}" width="${board.rect.w + 6}" fill="none"/>`
}
