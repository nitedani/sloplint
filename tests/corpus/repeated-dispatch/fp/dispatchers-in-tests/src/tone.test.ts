import { expect, test } from 'vitest'
import { tone } from './tone'
import type { Status } from './status'

function expected(status: Status): string {
  return status === 'failed' ? 'red' : status === 'done' ? 'green' : 'blue'
}

test('tones every status', () => {
  for (const status of ['failed', 'done', 'queued'] as const) expect(tone(status)).toBe(expected(status))
})
