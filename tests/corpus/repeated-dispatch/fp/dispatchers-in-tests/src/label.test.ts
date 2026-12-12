import { expect, test } from 'vitest'
import { isOver, label } from './label'
import type { Status } from './status'

function expected(status: Status): string {
  return status === 'queued' ? 'waits' : status === 'running' ? 'works' : 'ended'
}

test('labels every status', () => {
  for (const status of ['queued', 'running', 'done'] as const) expect(label(status)).toBe(expected(status))
  expect(isOver('failed')).toBe(true)
})
