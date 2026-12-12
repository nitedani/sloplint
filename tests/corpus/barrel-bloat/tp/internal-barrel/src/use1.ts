import { charlie, delta } from './parts'

export function use1(value: number): number {
  return charlie(value) + delta(value)
}
