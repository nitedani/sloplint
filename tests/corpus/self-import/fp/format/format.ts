import { pad } from './pad'

export function format(text: string): string {
  return pad(text.trim())
}
