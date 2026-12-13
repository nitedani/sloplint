export function greet(name = 'friend') {
  return name ?? 'stranger'
  // ^ unnecessary-condition
}
