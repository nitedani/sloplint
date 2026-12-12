export function settle(ok: boolean, resolve: () => void, reject: () => void) {
  ok ? resolve() : reject()
  // ^ side-effect-ternary
  ;(ok ? resolve : reject)()
  ;(ok ? resolve() : reject())
  // ^ side-effect-ternary
}
