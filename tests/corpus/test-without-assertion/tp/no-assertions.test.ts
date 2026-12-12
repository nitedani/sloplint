function setup() {
  return { count: 0 }
}

function walk(n: number): void {
  if (n > 0) visit(n)
}

function visit(n: number): void {
  walk(n - 1)
}

test('increments', () => {
// ^ test-without-assertion
  const state = setup()
  state.count += 1
  console.log(state.count)
})

it('walks the cycle', () => {
// ^ test-without-assertion
  const n = 3
  walk(n)
  visit(n)
})
