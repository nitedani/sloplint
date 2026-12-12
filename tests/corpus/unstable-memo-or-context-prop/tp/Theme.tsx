import { createContext, memo, useState, type ReactNode } from 'react'

const Theme = createContext({ dark: false, toggle: () => {} })

const Row = memo(function Row({ onPick }: { onPick: () => void }) {
  return <li onClick={onPick} />
})

export function ThemeProvider({ children }: { children: ReactNode }) {
  const [dark, setDark] = useState(false)
  const value = { dark, toggle: () => setDark(!dark) }
  const row = <Row onPick={() => setDark(true)} />
  // ^ unstable-memo-or-context-prop
  return <Theme.Provider value={value}>{row}{children}</Theme.Provider>
  // ^ unstable-memo-or-context-prop
}
