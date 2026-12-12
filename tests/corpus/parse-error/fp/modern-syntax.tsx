type Props = { items: readonly string[]; render?: <T,>(x: T) => T }
export const List = ({ items }: Props) => <ul>{items.map((i) => <li key={i}>{i satisfies string}</li>)}</ul>
export class Box<T> {
  #value?: T
  // ^ mutable-private-field
  static #count = 0
  // ^ mutable-private-field
  accessor label = ''
  get value() {
    return this.#value ?? (Box.#count, undefined)
  }
}
export const big = 10n ** 3n
using _ = { [Symbol.dispose]() {} }
