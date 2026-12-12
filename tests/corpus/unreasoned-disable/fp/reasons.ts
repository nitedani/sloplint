// eslint-disable-next-line no-console -- the CLI prints to stdout
console.log('x')
// ^ console-log
// biome-ignore lint/style/noParameterAssign: the parser rewinds its cursor
export const y = 1
/* oxlint-disable no-alert -- a kiosk build shows native alerts */
export const z = 2

// The linter cannot see the caller's dynamic lookups.
// eslint-disable-next-line @typescript-eslint/no-unused-vars
export const names = ['dryRun']
// biome-ignore format
export const next = 1
// prettier-ignore
export const format = (value: string) => value
