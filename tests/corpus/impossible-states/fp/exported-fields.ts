export class Loader {
  busy = false
  failure: string | null = null
  result: string | null = null

  async load(url: string): Promise<void> {
    this.busy = true
    this.failure = null
    this.result = null
    try {
      this.result = await (await fetch(url)).text()
    } catch (error) {
      this.failure = String(error)
    }
    this.busy = false
  }
}
