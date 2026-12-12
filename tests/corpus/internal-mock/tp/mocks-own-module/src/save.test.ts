import { save } from './db'

vi.mock('./db')
// ^ internal-mock
test('save', () => expect(save()).toBe(1))
