import { restore, send } from './sending'

const sending = Math.random() > 0.5 ? await send(['a', 'b'], 'hello') : restore({})
export const said = sending.sent ?? sending.unsent ?? sending.start?.title
