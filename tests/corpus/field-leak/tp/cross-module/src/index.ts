import { Queue, type Job } from './queue'

export function report(queue: Queue, job: Job) {
  const local = new Queue('local')
  return [
    queue._pending.length,
    // ^ field-leak
    job._retries,
    // ^ field-leak
    local._pending,
    // ^ field-leak
    Queue._instances,
    // ^ field-leak
    job.title,
  ]
}
