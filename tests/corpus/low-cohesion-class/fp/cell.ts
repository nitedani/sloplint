export class Session {
  private readonly events: string[] = []
  private cursor = 0
  private label = ''
  record(event: string) {
    this.events.push(event)
    this.cursor = this.events.length
  }
  replay() {
    return this.events.slice(0, this.cursor)
  }
  rewind() {
    this.cursor = 0
  }
  setLabel(label: string) {
    this.label = label
  }
  getLabel() {
    return this.label
  }
}
