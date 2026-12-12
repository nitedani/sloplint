import { parse } from 'core'
import { format } from 'core/format'
import type { parse as Parse } from '../../core/src/parse'

export const shown = format(parse('42'))
export type Parser = typeof Parse
