import { SetupLine } from './SetupLine'

export function App() {
  return (
    <main>
      <SetupLine label="Profile" />
      <SetupLine label="Account" />
      <SetupLine {...{ label: "Runs on", note: "here" }} />
    </main>
  )
}
