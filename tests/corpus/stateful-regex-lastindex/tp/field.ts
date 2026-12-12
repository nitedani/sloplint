export class Matcher {
  private readonly pattern = /token/g

  matches(text: string): boolean {
    return this.pattern.test(text)
    // ^ stateful-regex-lastindex
  }
}
