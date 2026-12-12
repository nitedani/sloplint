export class Builder {
  readonly parts: string[] = []
  add(part: string): Builder {
    // ^ return-this-type
    this.parts.push(part)
    return this
  }
}
