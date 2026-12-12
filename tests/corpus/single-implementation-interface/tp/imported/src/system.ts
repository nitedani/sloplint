import type { Clock } from './clock'

export class SystemClock implements Clock {
  now() {
    return Date.now()
  }
}
