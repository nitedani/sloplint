export class Queue {
  _pending: string[] = []

  add(job: string) {
    this._pending.push(job)
  }
}
