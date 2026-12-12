export function SetupLine({
  label,
  note,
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
