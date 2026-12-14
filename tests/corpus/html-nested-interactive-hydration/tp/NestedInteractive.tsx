function Counter() {
  return <button type="button">Count</button>
}

export function Toolbar({ onSave }: { onSave: () => void }) {
  return (
    <div>
      <button type="button" onClick={onSave}>
        <a href="/details">Details</a>
        // ^ html-nested-interactive-hydration
      </button>
      <a href="/item">
        <button type="button" onClick={onSave}>Copy</button>
        // ^ html-nested-interactive-hydration
      </a>
      <button type="button" onClick={onSave}>
        <Counter />
        // ^ html-nested-interactive-hydration
      </button>
    </div>
  )
}
