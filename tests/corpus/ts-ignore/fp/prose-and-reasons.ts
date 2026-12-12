// Never use @ts-ignore here: the types come from the schema.
export const a = 1
// @ts-expect-error the fixture passes a string on purpose
export const b: number = 'y'
/** The `@ts-nocheck` banner of generated files is stripped before upload. */
export const c = 2
