import { golf, hotel } from './parts'

export function use3(value: number): number {
  return golf(value) + hotel(value)
}
