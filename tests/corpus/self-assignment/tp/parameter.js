export function greet(name, fallback) {
  if (fallback) name = name
  // ^ self-assignment
  return `Hello ${name}`
}
