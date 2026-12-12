import { Queue } from './queue'

test('queues the job', () => {
  const queue = new Queue()
  queue.add('a')
  expect(queue._pending).toEqual(['a'])
})
