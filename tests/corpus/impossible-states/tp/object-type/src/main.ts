import { send } from './sending'

const sending = await send(['a', 'b'], 'hello')
export const said = sending.sent ?? sending.unsent ?? sending.start?.title
