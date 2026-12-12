import { Start } from './a'

export type Stop = (s: Start) => void
export const load = () => import('./a')
