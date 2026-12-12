export function render() {
  const read = () => title
  const title = 'Report'
  return read()
}

export class View {
  label = DEFAULT_LABEL
}

const DEFAULT_LABEL = 'none'
