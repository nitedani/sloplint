interface Range {
  start?: number
  end?: number
}

export function length(range: Range): number {
  if (range.start !== undefined && range.end !== undefined) {
    return range.end - range.start
  }
  if (range.start) {
    if (!range.end) throw new Error('start needs an end')
  }
  return 0
}
