import type { Config } from './index'

export function loadB(raw: string) {
  const config = JSON.parse(raw) as unknown as Config
  // ^ double-cast unvalidated-parse
  // @ts-expect-error the schema lags behind
  const config2: Config = { name: 1 }
  return [config, config2]
}
