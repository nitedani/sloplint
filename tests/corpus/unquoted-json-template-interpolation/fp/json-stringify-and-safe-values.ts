type Status = 'ok' | 'degraded' | 'failed'

export function formatHealth(url: string, status: Status, items: string[], rawCount: string): string {
  const serialized = `{"error":${JSON.stringify(url)}}`
  const encoded = `{"url":"${encodeURIComponent(url)}"}`
  const safeMeta = `{"status":"${status}","count":"${items.length}","n":"${Number(rawCount)}","ts":"${Date.now()}","kind":"${typeof url}"}`
  return serialized + encoded + safeMeta
}
