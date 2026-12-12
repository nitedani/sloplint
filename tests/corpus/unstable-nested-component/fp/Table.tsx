export function Table({ rows }: { rows: string[] }) {
  function Cell({ text }: { text: string }) {
    return <td>{text}</td>
  }
  return <table><tbody>{rows.map((row) => <tr key={row}><Cell text={row} /></tr>)}</tbody></table>
}
