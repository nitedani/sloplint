function make<T = string>(value: T) {
  return value
}
export const made = make<string>('a')
// ^ unnecessary-type-arguments
