function greet(name: string, greeting: string) {
// ^ constant-parameter
  return `${greeting}, ${name}`
}

export const all = [greet('Ada', 'Hello'), greet('Alan', 'Hello'), greet('Grace', 'Hello')]
