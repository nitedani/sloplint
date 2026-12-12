interface Options {
  timeout: number
  retries: number[]
}
export function withDefaults(options: Options) {
  options.timeout = options.timeout || 1000
  // ^ param-mutation boolean-coercion-trap
  return options
}
export function lastRetry(options: Options) {
  options.retries.sort((a, b) => a - b)
  // ^ param-mutation
  return options.retries.at(-1)
}
export class Cart {
  total(items: number[]) {
    items.sort((a, b) => a - b)
    // ^ param-mutation
    return items.reduce((sum, n) => sum + n, 0)
  }
}
export default function first(items: string[]) {
  return items.shift()
  // ^ param-mutation
}
