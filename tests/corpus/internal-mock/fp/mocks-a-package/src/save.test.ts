import { save } from './db'

vi.mock('axios')
test('save', () => expect(save()).toBe(1))
