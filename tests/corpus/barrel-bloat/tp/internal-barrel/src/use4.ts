import { india, juliet } from './parts'

export function use4(value: number): number {
  return india(value) + juliet(value)
}
