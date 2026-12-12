const { start } = require('./server')

it('starts', (done) => {
  start().then(() => done(), done)
})

it('starts again', async () => {
  await start()
})
