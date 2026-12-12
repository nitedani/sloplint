import { BUTTON_LABEL } from '../components/Button'
// ^ generic-imports-specific

export function format(text: string) {
  return `${BUTTON_LABEL}: ${text}`
}
