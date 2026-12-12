export function isEmpty(items: string[], options: object): boolean {
  return items === [] || options === {}
  // ^ constant-binary-expression constant-binary-expression
}
