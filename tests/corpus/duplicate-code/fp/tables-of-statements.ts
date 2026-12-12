// Runs of statements of one shape are tables: one element per run, and a body made of the
// same few statements over and over is not three copies of itself.
export function addSellerFields(fields: Set<string>) {
  fields.add('city')
  fields.add('county')
  fields.add('createdAt')
  fields.add('id')
  fields.add('model')
  fields.add('year')
  fields.add('caseNumber')
  return fields.size
}

export function addBuyerFields(fields: Set<string>) {
  fields.add('city')
  fields.add('county')
  fields.add('createdAt')
  fields.add('id')
  fields.add('model')
  fields.add('year')
  return fields.size > 0
}

export function addAdminFields(fields: Set<string>) {
  fields.add('city')
  fields.add('county')
  fields.add('createdAt')
  fields.add('id')
  fields.add('model')
  fields.add('year')
  fields.add('vehicleType')
  fields.add('manufacturer')
  return [...fields]
}

export function registerRoutes(paths: string[], counts: Map<string, number>) {
  paths.push('/a')
  counts.set('/a', 0)
  paths.push('/b')
  counts.set('/b', 0)
  paths.push('/c')
  counts.set('/c', 0)
  paths.push('/d')
  counts.set('/d', 0)
  paths.push('/e')
  counts.set('/e', 0)
  paths.push('/f')
  counts.set('/f', 0)
  paths.push('/g')
  counts.set('/g', 0)
  paths.push('/h')
  counts.set('/h', 0)
  paths.push('/i')
  counts.set('/i', 0)
}
