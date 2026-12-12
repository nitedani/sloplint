import { Card, Panel } from './Card'

export function App() {
  return (
    <main>
      <Card title="a" />
      <Panel title="b" />
      <Panel title="c">
        <p>body</p>
      </Panel>
    </main>
  )
}
