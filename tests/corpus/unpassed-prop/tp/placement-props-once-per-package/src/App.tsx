import { Badge, Chip } from './Chips'

export function App() {
  return (
    <main>
      <Chip text="a" />
      <Chip text="b" />
      <Chip text="c" />
      <Badge count={1} />
      <Badge count={2} />
    </main>
  )
}
