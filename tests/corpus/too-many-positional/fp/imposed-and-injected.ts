export function draw(x: number, y: number, size: { width: number; height: number }) {
  return x * y * size.width * size.height
}
export const sum = [1].reduce((acc, value, index, all) => acc + value + index + all.length, 0)
export class Service {
  constructor(
    private readonly a: string,
    private readonly b: string,
    private readonly c: string,
    private readonly d: string,
  ) {}
  get all() {
    return [this.a, this.b, this.c, this.d]
  }
}

export function area(x: number, y: number, width: number, height: number) {
  return x * y * width * height
}
