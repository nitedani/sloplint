export function SetupLine({
  label,
  note,
  // ^ unpassed-prop
}: {
  label: string
  note?: string
}) {
  return (
    <div>
      {label}
      {note && <small>{note}</small>}
    </div>
  )
}
