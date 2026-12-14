import { ZodError } from 'zod'

export function isValidationFailure(err: unknown): boolean {
  return err instanceof ZodError
  // ^ dual-package-instanceof
}
