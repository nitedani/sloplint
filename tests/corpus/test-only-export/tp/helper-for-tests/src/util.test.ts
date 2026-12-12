import { forTests, used, type Clock } from './util'

test('x', () => expect(forTests() + used()).toBe(3))

const clock: Clock = { now: used }
test('clock', () => expect(clock.now()).toBe(1))
