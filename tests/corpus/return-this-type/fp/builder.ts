export class Builder {
  readonly parts: string[] = []
  add(part: string): this {
    this.parts.push(part)
    return this
  }
}
