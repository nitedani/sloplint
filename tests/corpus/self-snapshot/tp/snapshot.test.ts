import { expect, it } from 'vitest'
const render = (n: number) => `<p>${n}</p>`
it('renders', () => {
  expect(render(1)).toMatchSnapshot()
  // ^ self-snapshot
})
