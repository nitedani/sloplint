interface Options {
  timeout: number
}
export function withDefaults(options: Options): Options {
  return { ...options, timeout: options.timeout || 1000 }
}
export function applyDefaults(options: Options) {
  options.timeout ||= 1000
}
export function remember(ref: { current: number }) {
  ref.current = Date.now()
}
export function copyDefaults(options: Options) {
  const copy = { ...options }
  copy.timeout = 1000
  return copy
}
interface Settings {
  set(key: string, value: string): Promise<void>
}
export async function saveTheme(settings: Settings, theme: string) {
  await settings.set('theme', theme)
}
export function saveFont(settings: Settings, font: string) {
  return settings.set('font', font)
}
export function scoped(settings: Settings) {
  return { set: (key: string, value: string) => settings.set(`scoped.${key}`, value) }
}
export function asks(ctx: { asking?: string }, pageContext: { user?: string }, seen: Set<string>) {
  ctx.asking = 'question'
  pageContext.user = 'anonymous'
  seen.add('asks')
}
interface Held {
  refs: number
}
function letGo(held: Held) {
  held.refs--
}
export class Pool {
  release(held: Held) {
    letGo(held)
  }
  private bump(held: Held) {
    // ^ unused-private-class-member
    held.refs++
  }
}
