export function read(load: () => string, close: () => void, items: string[]) {
  try {
    return load()
  } finally {
    for (const item of items) {
      if (item === 'stop') break
    }
    const done = () => {
      close()
      return true
    }
    done()
  }
}
