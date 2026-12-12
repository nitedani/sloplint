let reach: string | undefined
declare function forwarder(): Promise<string>

async function connect(): Promise<string> {
  if (reach === undefined) {
    const url = await forwarder()
    reach = url
  }
  return reach
}

test('reads through the forwarder', async () => {
  expect(await connect()).toBe('redis://localhost')
})
