import { format } from 'core/format'
import { parse } from '../../core/src/parse'
// ^ layer-inversion

export const shown = format(parse('42'))
