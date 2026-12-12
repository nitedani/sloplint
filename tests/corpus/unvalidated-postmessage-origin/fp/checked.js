const ORIGIN = 'https://app.example.com'

export function listen(show, signal) {
  window.addEventListener(
    'message',
    (event) => {
      if (event.origin !== ORIGIN) return
      show(event.data)
    },
    { signal },
  )
}

export function report(survey) {
  window.parent.postMessage({ survey }, ORIGIN)
}

export function ping() {
  window.parent.postMessage('ready', '*')
}
