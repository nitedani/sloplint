// A 304 response carries no body (RFC 9110 §15.4.5), nor does one to HEAD (RFC 9110 15.4.5).
export const NO_BODY = [204, 304]
// Header names are tokens, per section 5.6.2, sec. 5.1.1 and sections 15.5.9 and 15.6 of it.
export const TOKEN = /^[!#$%&'*+.^_`|~0-9A-Za-z-]+$/
// Listen on 0.0.0.0 so other machines reach it; 127.0.0.1 and 192.168.1.20 stay local.
export const HOST = '0.0.0.0'
// Speaks HTTP/1.1 and TLS 1.3 only.
export const PROTOCOLS = ['http/1.1']
