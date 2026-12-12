export function double(call: (value: string) => void, input: unknown) {
  call(input as never)
  // ^ unsafe-type-assertion
}
