declare function createRoom(): Promise<{ onChange: () => void; snapshot: () => number }>
test('room methods are stable across reads', async () => {
  const room = await createRoom()
  const stable = room.onChange === room.onChange && room.snapshot === room.snapshot
  expect(stable).toBe(true)
  expect(room.snapshot()).toBe(0)
})
