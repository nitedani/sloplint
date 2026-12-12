export interface Pair {
  left: string
  right: string
  top: string
  bottom: string
}

export function horizontal({ left, right, top: _top, bottom: _bottom }: Pair) {
  return [left, right]
}
