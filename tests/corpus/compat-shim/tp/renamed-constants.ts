export const PROJECT_VERSION = '0.4.0'
export const versionDeprecated = PROJECT_VERSION
// ^ compat-shim
export const MAX_FRAMES = 64
export const OLD_MAX_FRAMES = MAX_FRAMES
// ^ compat-shim
export function newFn() {
  return 1
}
export const oldFn = newFn
// ^ compat-shim
