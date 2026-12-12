import { helper } from './helpers'
// ^ unresolved-import
import { config } from '@/config'
// ^ unresolved-import
export { theme } from '../theme.js'
// ^ unresolved-import

export async function load() {
  const stale = require('./stale')
  // ^ unresolved-import
  return [helper, config, stale, await import('./lazy')]
  // ^ unresolved-import
}
