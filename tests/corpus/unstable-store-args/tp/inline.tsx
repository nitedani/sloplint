import { useSyncExternalStore } from 'react'
export function useOnline() {
  return useSyncExternalStore((notify) => {
    // ^ unstable-store-args
    addEventListener('online', notify)
    return () => removeEventListener('online', notify)
  }, () => navigator.onLine)
}
