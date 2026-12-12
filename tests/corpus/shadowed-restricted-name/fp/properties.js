export const limits = { NaN: 0, Infinity: 1, undefined: 2 }
export const isMissing = (value) => value === undefined || Number.isNaN(value)
