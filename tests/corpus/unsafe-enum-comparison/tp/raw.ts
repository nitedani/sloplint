export enum Color {
  Red = 'red',
  Green = 'green',
}
export const isRed = (color: Color) => color === 'red'
// ^ unsafe-enum-comparison
