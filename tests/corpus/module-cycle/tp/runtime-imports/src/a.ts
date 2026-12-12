import { stop } from './b'
// ^ module-cycle

export const start = () => stop()
export const name = 'a'
