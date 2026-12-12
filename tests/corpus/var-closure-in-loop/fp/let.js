export function handlers(count) {
  const out = []
  for (let i = 0; i < count; i++) {
    out.push(() => i)
  }
  for (var j = 0; j < count; j++) {
    ;[j].forEach(() => out.push(j))
  }
  return out
}
