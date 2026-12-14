export function Report({ rows }: { rows: { id: string; label: string }[] }) {
  return (
    <div>
      <p>
        <div>Summary</div>
        // ^ html-nested-interactive-hydration
      </p>
      <table>
        {rows.map((row) => (
          <tr key={row.id}>
            // ^ html-nested-interactive-hydration
            <td>{row.label}</td>
          </tr>
        ))}
      </table>
      <form>
        <form>
          // ^ html-nested-interactive-hydration
          <input type="text" defaultValue="x" />
        </form>
      </form>
    </div>
  )
}
