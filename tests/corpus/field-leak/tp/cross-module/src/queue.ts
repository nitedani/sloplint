export class Queue {
  static _instances = 0
  _pending: string[] = []
  protected limit = 10

  constructor(private readonly name: string) {}

  add(job: string) {
    this._pending.push(job)
    return this.name
  }
}

export interface Job {
  _retries: number
  title: string
}
