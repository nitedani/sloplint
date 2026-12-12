export function Button({ label, ...rest }: { label: string; className?: string }) {
  return <button className="primary" {...rest}>{label}</button>
}
