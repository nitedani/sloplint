import { addItem, HEADER, items, STATUS } from './state'

export function add(text: string, frame: number[]) {
  addItem(text)
  frame[HEADER] = 1
  let status = 0
  status = STATUS.ok
  return [status, items.length, items.map((i) => i.length)]
}
