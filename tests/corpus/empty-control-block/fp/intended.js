export function drain(queue, ready, save) {
  while (queue.shift()) {}
  if (ready) {
    // nothing to do until the next tick
  }
  if (!ready) {
  } else {
    save()
  }
}
