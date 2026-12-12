export function pick(ok: boolean, a: () => number, b: () => number) {
  const value = ok ? a() : b()
  const run = () => (ok ? a() : b())
  console.log(ok ? 'a' : 'b')
  // ^ console-log
  return ok ? value : run()
}
