declare function it(name: string, fn: () => void): void
declare function expect(v: unknown): { toBe(expected: unknown): void }
declare function run(v: number): number

let adapter: (() => string) | undefined
let installed = false

function setBroadcastAdapter(next: (() => string) | undefined) {
  adapter = next
  installed = next !== undefined
}

it('only mutates local let inside test', () => {
  let localCount = 0
  localCount += 1
  setBroadcastAdapter(() => 'ok')
  expect(run(localCount)).toBe(1)
  expect(installed).toBe(true)
  expect(adapter?.()).toBe('ok')
})
