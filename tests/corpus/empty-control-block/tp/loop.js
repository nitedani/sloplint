export function keys(object) {
  for (const _key in object) {}
  // ^ empty-control-block
  return Object.keys(object)
}
