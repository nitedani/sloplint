import { type Stop, load } from './b'

export const start = (stop?: Stop) => load().then(() => stop)
// ^ then-chain
export interface Start {
  at: number
}
