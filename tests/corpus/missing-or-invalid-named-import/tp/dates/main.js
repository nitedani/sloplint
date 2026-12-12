import { formatDate, parseDate } from './dates.js'
// ^ missing-or-invalid-named-import
import today from './dates.js'
// ^ missing-or-invalid-named-import

export const shown = formatDate(parseDate(today))
