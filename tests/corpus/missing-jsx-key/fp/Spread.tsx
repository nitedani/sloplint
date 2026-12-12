interface Row {
  key: string
  label: string
}

export function Rows({ rows }: { rows: Row[] }) {
  return <ul>{rows.map((row) => <li {...row}>{row.label}</li>)}</ul>
}

export function Single({ label }: { label: string }) {
  return <p>{label}</p>
}
