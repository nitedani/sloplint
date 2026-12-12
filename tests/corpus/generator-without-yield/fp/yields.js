export function* ids(count) {
  for (let i = 0; i < count; i++) {
    yield i
  }
}

export function* none() {}
