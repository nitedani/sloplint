import { getSessions } from './store'

test('records a session', () => {
  getSessions().set('a', 1)
  expect(getSessions().size).toBe(1)
})
