export enum Level {
  Low,
  High,
}
export function parse(raw: number): Level {
  return raw
  // ^ unsafe-enum-assignment
}
