import { Vector3 } from 'three'
import dayjs from 'dayjs'

export function distance(a: Vector3, b: Vector3) {
  const d = a.clone()
  d.sub(b)
  return d.length()
}

export function nextDay(s: string) {
  const day = dayjs(s).clone()
  return day.add(1, 'day').format('YYYY-MM-DD')
}

export function total(measures: { clone(): number[] }) {
  const copy = measures.clone()
  return copy.length
}
