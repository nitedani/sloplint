interface Upload {
  size: number
}

export function inRange(index: number, items: string[], upload: Upload): boolean {
  return index >= 0 && index < items.length && upload.size >= 0
}
