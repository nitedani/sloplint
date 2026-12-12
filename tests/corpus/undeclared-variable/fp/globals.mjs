/* global analytics */
export function track(event) {
  if (typeof gtag === 'function') gtag('event', event)
  analytics.track(event)
  chrome.runtime.sendMessage(event)
  return [window.location.href, process.env.NODE_ENV, structuredClone(event), new URL('https://example.com'), undefined]
}
