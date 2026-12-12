import { pad } from './format'
// ^ self-import module-cycle

export function pad(text: string): string {
  return text.padStart(4)
}

export function format(text: string): string {
  return pad(text.trim())
}
