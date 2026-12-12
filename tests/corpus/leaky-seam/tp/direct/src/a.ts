import { getSettings, listPlugins } from './registry'

export function install(name: string) {
  listPlugins().push(name)
  getSettings().theme = name
}
