import { expect, test } from 'vitest'
import { isEnded } from './record'

type RunStatus = 'running' | 'done' | 'stopped' | 'failed'

test('every status but running is an end', () => {
  const ended: RunStatus[] = ['done', 'stopped', 'failed']
  expect(ended.every(isEnded)).toBe(true)
  expect(isEnded('running')).toBe(false)
})
