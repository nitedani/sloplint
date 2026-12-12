export function label(done: boolean) {
  let text = ''
  try {
  // ^ unthrowing-try
    text = done ? 'done' : 'open'
  } finally {
    text += '.'
  }
  return text
}
