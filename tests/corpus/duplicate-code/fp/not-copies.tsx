declare function insert(table: string, rows: object[]): Promise<void>

// `a + b` against `a + a`: the locals do not map one to one.
export function sumPair(a: number, b: number) {
  const total = a + b
  console.info(total)
  const doubled = total * 2
  console.info(doubled)
  const halved = doubled / 2
  // ^ single-use-alias
  return halved
}

export function sumTwice(a: number, b: number) {
  const total = a + a
  console.info(total)
  const doubled = total * 2
  console.info(doubled)
  const halved = doubled / 2
  // ^ single-use-alias
  return halved
}

// Tables and seed data are one element each, whatever their size.
export function colors() {
  return { red: '#f00', green: '#0f0', blue: '#00f', black: '#000', white: '#fff', gray: '#888' }
}

export function sizes() {
  return { small: 8, medium: 12, large: 16, huge: 24, giant: 32, tiny: 4 }
}

export function weights() {
  return { light: 300, normal: 400, medium: 500, bold: 700, heavy: 900, thin: 100 }
}

export async function seed() {
  await insert('users', [{ name: 'ada' }, { name: 'grace' }, { name: 'alan' }])
  await insert('teams', [{ name: 'core' }, { name: 'web' }, { name: 'infra' }])
  await insert('roles', [{ name: 'admin' }, { name: 'member' }, { name: 'guest' }])
  await insert('tags', [{ name: 'a' }, { name: 'b' }, { name: 'c' }])
  await insert('posts', [{ name: 'hello' }, { name: 'world' }, { name: 'again' }])
  await insert('pages', [{ name: 'home' }, { name: 'about' }, { name: 'blog' }])
  await insert('links', [{ name: 'x' }, { name: 'y' }, { name: 'z' }])
}

export function LoginForm({ onSubmit }: { onSubmit: () => void }) {
  return (
    <form onSubmit={onSubmit}>
      <label>Email<input name="email" type="email" /></label>
      <label>Password<input name="password" type="password" /></label>
      <button type="submit">Sign in</button>
    </form>
  )
}

export function SignupForm({ onSubmit }: { onSubmit: () => void }) {
  return (
    <form onSubmit={onSubmit}>
      <label>Email<input name="email" type="email" /></label>
      <label>Password<input name="password" type="password" /></label>
      <button type="submit">Sign up</button>
    </form>
  )
}

export function ResetForm({ onSubmit }: { onSubmit: () => void }) {
  return (
    <form onSubmit={onSubmit}>
      <label>Email<input name="email" type="email" /></label>
      <label>Password<input name="password" type="password" /></label>
      <button type="submit">Reset</button>
    </form>
  )
}
