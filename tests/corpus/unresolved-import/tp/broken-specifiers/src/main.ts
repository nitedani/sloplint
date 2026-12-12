import { helper } from './helpers'
// ^ unresolved-import
import { config } from '@/config'
// ^ unresolved-import
export { theme } from '../theme.js'
// ^ unresolved-import

export async function load() {
  const legacy = require('./legacy')
  // ^ unresolved-import
  return [helper, config, legacy, await import('./lazy')]
  // ^ unresolved-import
}
