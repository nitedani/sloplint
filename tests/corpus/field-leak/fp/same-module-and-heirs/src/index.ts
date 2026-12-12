import { Queue, size } from './queue'

class BoundedQueue extends Queue {
  isFull(other: Queue) {
    return other._pending.length >= other.limit
  }
}

class PriorityQueue extends BoundedQueue {
  first(other: Queue) {
    return other._pending[0]
  }
}

export const queues = [new BoundedQueue(), new PriorityQueue(), size(new Queue()), Queue.drain(new Queue())]
