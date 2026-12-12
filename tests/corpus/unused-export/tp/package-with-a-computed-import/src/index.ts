import { greet } from './greet'

const name = process.argv[2] ?? 'a'
await import(name)
console.log(greet())
// ^ console-log
