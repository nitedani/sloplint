export function buildPayload(actor: string, message: string): string {
  const tags = `["${actor}", "audit"]`
  // ^ unquoted-json-template-interpolation
  const body = `{"message": "${message}", "code": 400}`
  // ^ unquoted-json-template-interpolation
  return tags + body
}
