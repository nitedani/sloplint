import { SetupLine } from './SetupLine'

const rows = [SetupLine]

export function App() {
  return (
    <main>
      <SetupLine label="Profile" />
      <SetupLine label="Account" />
      <SetupLine label="Runs on" />
      {rows.length}
    </main>
  )
}
