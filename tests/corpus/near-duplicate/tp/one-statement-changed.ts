declare function send(path: string, body: object): Promise<Response>

export async function createInvoice(invoice: { id: string; total: number }) {
// ^ near-duplicate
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

export async function updateInvoice(invoice: { id: string; total: number }) {
  if (invoice.total < 0) throw new Error('negative total')
  const body = JSON.stringify(invoice)
  console.info('updating', invoice.id)
  const response = await send(`/invoices/${invoice.id}`, { body, method: 'PUT' })
  if (!response.ok) throw new Error('update failed')
  const updated = await response.json()
  // ^ unsafe-any-leak
  console.info('updated', updated.id)
  // ^ unsafe-any-leak
  return updated
  // ^ unsafe-any-leak
}
