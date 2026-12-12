export function connect(url: string, { retries }: { retries: number }) {
  return { url, retries }
}
export function ids(rows: Array<{ id: string }>) {
  return rows.map(({ id }, index) => `${index}:${id}`)
}
class Base {
  handle(event: { type: string }, next: () => void) {
    next()
    return event
  }
}
export class Logger extends Base {
  handle({ type }: { type: string }, next: () => void) {
    console.log(type)
    // ^ console-log
    return super.handle({ type }, next)
  }
}
