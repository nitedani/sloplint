import { load } from './load'

test('loads', () => load('/x').then((body) => expect(body).toEqual({ ok: true })))
