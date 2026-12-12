export class Settings {
  values: Record<string, string> = {}

  get theme(): string {
    this.values.theme
  }
}
