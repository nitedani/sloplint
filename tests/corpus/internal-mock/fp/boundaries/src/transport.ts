import { request } from 'node:https'
export const transport = () => request('https://example.com')
