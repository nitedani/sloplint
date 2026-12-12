export function stringifyArgs(stringify: (a: unknown) => string, args: unknown) {
  try {
    return stringify(args)
  } catch {
    // ^ swallowed-error
    return '[unserializable arguments]'
  }
}
