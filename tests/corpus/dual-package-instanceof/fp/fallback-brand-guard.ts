import { ZodError } from 'zod'

export function isValidationFailure(err: unknown): boolean {
  return err instanceof ZodError || (typeof err === 'object' && err !== null && 'issues' in err)
}
