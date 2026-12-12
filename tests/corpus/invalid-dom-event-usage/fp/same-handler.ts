export function watch(target: EventTarget, onScroll: () => void) {
  const handler = () => onScroll()
  target.addEventListener('scroll', handler)
  return () => target.removeEventListener('scroll', handler)
}

export async function submit(event: Event, save: () => Promise<void>) {
  const form = event.currentTarget
  await save()
  return form
}
