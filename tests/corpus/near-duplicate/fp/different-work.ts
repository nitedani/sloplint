declare function send(path: string, body: object): Promise<Response>

export async function createInvoice(invoice: { id: string; total: number }) {
  if (invoice.total < 0) throw new Error('negative total')
  const body = JSON.stringify(invoice)
  console.info('creating', invoice.id)
  const response = await send('/invoices', { body })
  if (!response.ok) throw new Error('create failed')
  const created = await response.json()
  // ^ unsafe-any-leak
  console.info('created', created.id)
  // ^ unsafe-any-leak
  return created
  // ^ unsafe-any-leak
}

export async function archiveInvoices(ids: string[]) {
  if (ids.length === 0) return []
  const unique = [...new Set(ids)]
  const responses = await Promise.all(unique.map((id) => send(`/invoices/${id}/archive`, {})))
  const archived = unique.filter((_, i) => responses[i].status !== 404)
  const failed = unique.length - archived.length
  if (failed > 0) console.warn('not found', failed)
  console.info('archived', archived.length)
  return archived
}
