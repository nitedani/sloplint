import { useSyncExternalStore } from 'react'
function subscribe(notify: () => void) {
  addEventListener('online', notify)
  return () => removeEventListener('online', notify)
}
const online = () => navigator.onLine
export function useOnline() {
  return useSyncExternalStore(subscribe, online)
}
