export const evens = (values: number[]) => values.reduce((all, value) => (value % 2 ? all : [...all, value]), [] as number[])
// ^ reduce-initializer-cast boolean-coercion-trap
