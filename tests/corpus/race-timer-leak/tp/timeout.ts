export function withTimeout<T>(work: Promise<T>, ms: number) {
  return Promise.race([work, new Promise<never>((_, reject) => setTimeout(() => reject(new Error(`timed out after ${ms}ms`)), ms))])
  // ^ race-timer-leak
}
