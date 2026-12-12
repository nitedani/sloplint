export function Inbox({ messages, title }: { messages: string[]; title: string }) {
  return (
    <section>
      {messages.length > 0 && <ul><li>{messages[0]}</li></ul>}
      {title && <h2>{title}</h2>}
    </section>
  )
}
