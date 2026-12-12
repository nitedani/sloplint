export type ArgumentList<T> = T extends (...args: any[]) => any ? Parameters<T> : never
export type ChildLookup<T> = { [K in keyof T]: T[K] extends Array<any> ? T[K][number] : K }
export type NumericKeys<T extends ReadonlyArray<any>> = keyof T & number
