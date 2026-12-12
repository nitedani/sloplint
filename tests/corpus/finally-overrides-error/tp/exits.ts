export function read(load: () => string) {
  try {
    return load()
  } finally {
    return 'fallback'
    // ^ finally-overrides-error
  }
}

export function each(items: string[], load: (item: string) => string) {
  for (const item of items) {
    try {
      load(item)
    } finally {
      continue
      // ^ finally-overrides-error
    }
  }
}
