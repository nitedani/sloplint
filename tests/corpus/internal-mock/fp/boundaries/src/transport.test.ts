import { fetchData } from './rpc'
import { transport } from './transport'

vi.mock('./rpc')
vi.mock('./transport')
test('transport seam', async () => {
  transport()
  expect(await fetchData()).toBe(2)
})
