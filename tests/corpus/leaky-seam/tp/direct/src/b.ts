import { listPlugins } from './registry'

export function reset() {
  listPlugins().splice(0)
}
