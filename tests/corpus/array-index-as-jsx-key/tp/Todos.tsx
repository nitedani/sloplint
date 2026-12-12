import { useState } from 'react'

export function Todos() {
  const [todos, setTodos] = useState<string[]>([])
  const add = (text: string) => setTodos([text, ...todos])
  const rows = todos.map((todo, i) => <li key={i}>{todo}</li>)
  // ^ array-index-as-jsx-key
  return <ul onClick={() => add('new')}>{rows}</ul>
}
