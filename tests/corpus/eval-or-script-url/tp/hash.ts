export function runFromHash(): unknown {
  return eval(location.hash.slice(1))
  // ^ eval-or-script-url
}
