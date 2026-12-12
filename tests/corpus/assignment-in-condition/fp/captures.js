export function matches(re, text) {
  const found = []
  let match
  while ((match = re.exec(text))) found.push(match[0])
  if (match = re.exec(text)) found.push(match[0])
  return found
}
