import { formatDate, parseDate } from './dates.js'
import { legacy } from './old.cjs'
import { join } from './barrel.js'
import { stamp } from './exported.js'

export const shown = formatDate(parseDate('2020-01-01')) + legacy + join('a') + stamp()
