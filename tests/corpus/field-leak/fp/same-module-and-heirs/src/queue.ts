export class Queue {
  _pending: string[] = []
  protected limit = 10

  static drain(queue: Queue) {
    return queue._pending.splice(0)
  }
}

export const size = (queue: Queue) => queue._pending.length
