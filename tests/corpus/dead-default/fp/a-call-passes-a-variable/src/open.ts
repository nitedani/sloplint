import { connect } from './connect'

export function open() {
  return [connect('a', 5), connect('b', 0), connect('c', Number(process.env.RETRIES))]
}
