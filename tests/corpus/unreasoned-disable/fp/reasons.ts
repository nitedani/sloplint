// eslint-disable-next-line no-console -- the CLI prints to stdout
console.log('x')
// ^ console-log
// biome-ignore lint/style/noParameterAssign: the parser rewinds its cursor
export const y = 1
/* oxlint-disable no-alert -- a kiosk build shows native alerts */
export const z = 2
