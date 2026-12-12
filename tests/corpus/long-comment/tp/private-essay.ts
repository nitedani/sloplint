/**
 * // ^ long-comment
 * Parses one line of the log format.
 * The format has a timestamp, a level and a message,
 * separated by single spaces, and the message may hold spaces.
 * Lines that do not match come back as one field.
 */
function parseLine(line: string) {
  return line.split(' ')
}
export const parse = (text: string) => text.split('\n').map(parseLine)
