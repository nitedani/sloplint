import { makeUser } from './testing/factory'
import { run } from './index'

test('user', () => expect(makeUser().id).toBe(run()))
