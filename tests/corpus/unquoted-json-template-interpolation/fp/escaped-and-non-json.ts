function escapeJsonString(input: string): string {
  return input.replace(/\\/g, '\\\\').replace(/"/g, '\\"')
}

export function buildTemplates(id: string, msg: string): string {
  const escaped = `{"message":"${escapeJsonString(msg)}"}`
  const replaced = `{"message":"${msg.replace(/\\/g, '\\\\').replace(/"/g, '\\"')}"}`
  const cssSelector = `[data-id="${id}"]`
  const graphql = `{ user(id: "${id}") { name } }`
  return escaped + replaced + cssSelector + graphql
}
