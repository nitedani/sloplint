export function schedule(code: string) {
  setTimeout('refresh()', 100)
  // ^ implied-eval
  return new Function(code)
  // ^ implied-eval
}
