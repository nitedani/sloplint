export function warnAboutAliases(aliases: string[]) {
  // TO-DO/eventually: re-implement this warning https://github.com/acme/app/issues/12
  return
  aliases.forEach((alias) => console.warn(alias))
}

export function validate(input: string) {
  throw new Error('validation is off') // TODO: https://github.com/acme/app/issues/13
  return input.trim()
}
