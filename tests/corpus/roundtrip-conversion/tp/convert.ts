export function label(value: unknown) {
  return String(String(value))
  // ^ roundtrip-conversion unnecessary-type-conversion
}
