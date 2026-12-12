export enum Level {
  Low,
  High,
}
export function parse(raw: number): Level {
  return raw === 1 ? Level.High : Level.Low
}
