export class Deferred<T> {
  constructor(private readonly value: T) {}

  then(resolve: (value: T) => void) {
    resolve(this.value)
  }
}

export const lazy = {
  then(resolve: (value: number) => void) {
    resolve(1)
  },
}
