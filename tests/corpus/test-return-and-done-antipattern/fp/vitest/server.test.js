import { it } from 'vitest'
import { start } from './server'

it('starts', async (done) => {
  await start()
  done.skip()
})
