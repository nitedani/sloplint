import React from 'react'
import type { ReactNode } from 'react'

declare global {
  interface Window {
    appVersion: string
  }
}

export function Card<T>(_unused: T, { title, ...rest }: { title: string; hidden?: boolean; id?: string; children?: ReactNode }) {
// ^ single-use-type-parameter
  const { hidden, ...props } = rest
  const _ignored = 1
  const handler = function named() {}
  handler()
  return <section {...props}>{title}</section>
}

export const sum = (...values: number[]) => values.length
export type Callback = (...args: unknown[]) => void
export enum Mode {
  Light,
  Dark,
}
