import { forTests, used } from './util'

test('x', () => expect(forTests() + used()).toBe(3))
