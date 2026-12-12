import { request as httpRequest } from 'node:http'
import { request as httpsRequest } from 'node:https'
export const get = (url: URL) => (url.protocol === 'https:' ? httpsRequest(url) : httpRequest(url))
