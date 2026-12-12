import { useState } from 'react'
import ReactDOM from 'react-dom'

function App() {
  const [ready, setReady] = useState(false)
  setReady(true)
  // ^ react-broken-or-deprecated-api
  return <p ref="label">{String(ready)}</p>
  // ^ react-broken-or-deprecated-api
}

export function mount(root: HTMLElement) {
  ReactDOM.render(<App />, root)
  // ^ react-broken-or-deprecated-api
}
