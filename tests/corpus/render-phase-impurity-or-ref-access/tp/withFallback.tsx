import type { ComponentType, ReactNode } from 'react'

declare function usePage(): { fallback: ReactNode }

export function withFallback(Component: ComponentType, fallback?: ReactNode) {
  let shown = fallback
  return function WithFallback() {
    const page = usePage()
    if (shown === undefined) shown = page.fallback
    // ^ render-phase-impurity-or-ref-access
    return shown ?? <Component />
  }
}
