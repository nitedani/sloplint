export function handlers(count) {
  const out = []
  for (var i = 0; i < count; i++) {
    out.push(() => i)
    // ^ var-closure-in-loop
  }
  return out
}
