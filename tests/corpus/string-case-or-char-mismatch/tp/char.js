export function isComment(line) {
  return line.charAt(0) === '//'
  // ^ string-case-or-char-mismatch
}
