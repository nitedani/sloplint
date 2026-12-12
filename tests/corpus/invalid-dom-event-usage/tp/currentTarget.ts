export async function submit(event: Event, save: () => Promise<void>) {
  await save()
  const form = event.currentTarget
  // ^ invalid-dom-event-usage
  if (form instanceof HTMLFormElement) form.reset()
}
