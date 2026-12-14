import { EventEmitter } from 'node:events'

class AppError extends Error {}

export function classify(value: unknown): string {
  if (value instanceof AppError) return 'app'
  if (value instanceof TypeError) return 'type'
  if (value instanceof EventEmitter) return 'emitter'
  return 'other'
}
