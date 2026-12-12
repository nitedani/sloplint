import { createContext, useMemo, useState, type ReactNode } from 'react'

const Theme = createContext({ dark: false, toggle: () => {} })

export function ThemeProvider({ children }: { children: ReactNode }) {
  const [dark, setDark] = useState(false)
  const value = useMemo(() => ({ dark, toggle: () => setDark((d) => !d) }), [dark])
  return <Theme.Provider value={value}>{children}</Theme.Provider>
}
