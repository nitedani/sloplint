import { openStore } from './store'

test('reads a', () => {
  // @ts-expect-error the store's types lag behind
  expect(openStore().getAll('k')).toBeUndefined()
  expect((openStore() as any).keys()).toBeUndefined()
})
