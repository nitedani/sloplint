import { stop } from './b'
// ^ module-cycle

export const start = (n: number) => stop() + n
export const name = 'a'
