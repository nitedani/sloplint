export const evens = (values: number[]) => values.reduce<number[]>((all, value) => (value % 2 ? all : [...all, value]), [])
// ^ boolean-coercion-trap
