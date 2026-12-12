import type { Config } from './index'

export function loadC(raw: string) {
  const config = JSON.parse(raw) as unknown as Config
  // ^ double-cast single-use-alias unvalidated-parse
  return config
}
