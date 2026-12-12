import { removeAccount } from './accounts'

test('removes', () => {
  expect(removeAccount(['a'], 'a')).toEqual([])
})
