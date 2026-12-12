export function Chip({ text, className }: { text: string; className?: string }) {
  // ^ unpassed-prop
  return <span className={className}>{text}</span>
}

export function Badge({ count, style }: { count: number; style?: object }) {
  return <b style={style}>{count}</b>
}
