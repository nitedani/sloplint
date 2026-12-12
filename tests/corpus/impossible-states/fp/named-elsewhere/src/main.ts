import { send, type Sending } from './sending'

const offline: Sending = { sent: 'local', unsent: 'offline' }
const sending = Math.random() > 0.5 ? await send(['a', 'b'], 'hello') : offline
export const said = sending.sent ?? sending.unsent ?? sending.start?.title
