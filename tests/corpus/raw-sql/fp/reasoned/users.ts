declare const prisma: {
  $queryRawUnsafe(query: string): Promise<unknown>
  user: { findMany(): Promise<unknown[]> }
}

export async function users(column: 'name' | 'email') {
  // raw: a column name cannot be a bound parameter, and `column` is one of two literals
  const sorted = await prisma.$queryRawUnsafe(`SELECT * FROM users ORDER BY ${column}`)
  const all = await prisma.user.findMany()

  const again = await prisma.$queryRawUnsafe('SELECT ' + column + ' FROM users') // raw: the same literal column
  return [sorted, all, again]
}
