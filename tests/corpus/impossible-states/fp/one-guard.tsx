import { useState } from 'react'

export function Save({ save }: { save: () => Promise<void> }) {
  const [saving, setSaving] = useState(false)
  const [failed, setFailed] = useState<string | null>(null)
  async function run() {
    setSaving(true)
    setFailed(null)
    try {
      await save()
    } catch (e) {
      setFailed(String(e))
    } finally {
      setSaving(false)
    }
  }
  return <button onClick={run}>{saving ? '…' : (failed ?? 'Save')}</button>
}
