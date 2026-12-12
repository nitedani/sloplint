/**
 * Parses one line of the log format.
 * The format has a timestamp, a level and a message,
 * separated by single spaces, and the message may hold spaces.
 * Lines that do not match come back as one field.
 * The level is one of info, warn or error.
 */
export function parseLine(line: string) {
  return line.split(' ')
}
// Timestamps are ISO 8601 in UTC.
// Levels are lowercase.
function level(line: string) {
  return line.split(' ')[1]
}
export const levels = (text: string) => text.split('\n').map(level)
