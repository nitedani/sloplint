export function open(name: string) {
  return { name }
}

export function lock(db: { name: string }) {
  return `${db.name}.lock`
}
