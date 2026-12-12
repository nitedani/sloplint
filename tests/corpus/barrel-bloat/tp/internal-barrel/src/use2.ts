import { echo, foxtrot } from './parts'

export function use2(value: number): number {
  return echo(value) + foxtrot(value)
}
