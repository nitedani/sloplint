import { useState } from 'react'

export function Inbox({ messages }: { messages: string[] }) {
  const [unread] = useState(0)
  const list = <ul>{messages.length && <li>{messages[0]}</li>}</ul>
  // ^ leaked-jsx-render-value
  const badge = <b>{unread && <i>{unread}</i>}</b>
  // ^ leaked-jsx-render-value
  return <section>{list}{badge}</section>
}
