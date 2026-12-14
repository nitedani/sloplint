export function ValidLayout({ rows, onSave }: { rows: { id: string; name: string }[]; onSave: () => void }) {
  return (
    <div>
      <p>
        <span>Inline text</span> <a href="/docs">Docs</a> <button type="button" onClick={onSave}>Save</button>
      </p>
      <table>
        <thead>
          <tr>
            <th>Name</th>
          </tr>
        </thead>
        <tbody>
          {rows.map((row) => (
            <tr key={row.id}>
              <td>{row.name}</td>
            </tr>
          ))}
        </tbody>
      </table>
      <form>
        <button type="submit">Submit</button>
      </form>
    </div>
  )
}
