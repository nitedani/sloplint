importScripts('plan.js')

function next(state) {
  return planVisits(state)
}

self.onmessage = (event) => self.postMessage(next(event.data))
