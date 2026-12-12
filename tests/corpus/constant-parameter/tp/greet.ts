function greet(name: string, greeting: string) {
// ^ constant-parameter
  return `${greeting}, ${name}`
}

export function all() {
  return [greet('Ada', 'Hello'), greet('Alan', 'Hello'), greet('Grace', 'Hello')]
}
