import { type Stop, load } from './b'

export const start = (stop?: Stop) => load().then(() => stop)
export interface Start {
  at: number
}
