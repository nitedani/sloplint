export function start(run) {
  const value = run
  (function () {})()
  // ^ unexpected-multiline-call
  return [value, run]
}
