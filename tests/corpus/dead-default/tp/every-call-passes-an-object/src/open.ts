import { connect } from './connect'

export function open() {
  return [connect('a', { retries: 1 }), connect('b', {})]
}
