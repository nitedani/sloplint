export function listen(show, signal) {
  window.addEventListener(
    // ^ unvalidated-postmessage-origin
    'message',
    (event) => {
      show(event.data)
    },
    { signal },
  )
}

export function report(survey) {
  window.parent.postMessage({ survey }, '*')
  // ^ unvalidated-postmessage-origin
}
