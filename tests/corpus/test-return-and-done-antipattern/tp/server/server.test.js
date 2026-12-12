const { start } = require('./server')

it('starts', async (done) => {
  // ^ test-return-and-done-antipattern
  await start()
  done()
})

it('starts later', (done) => start().then(() => done()))
// ^ test-return-and-done-antipattern
