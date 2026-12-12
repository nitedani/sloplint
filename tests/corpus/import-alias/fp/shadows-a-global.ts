import { type PointerEvent as ReactPointerEvent } from 'react'
import { setTimeout as sleep } from 'node:timers/promises'
export async function onDown(event: ReactPointerEvent) {
  await sleep(10)
  return event.clientX
}
