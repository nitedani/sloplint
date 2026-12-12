declare const prisma: {
  $queryRaw(strings: TemplateStringsArray, ...values: unknown[]): Promise<unknown>
  user: { findMany(): Promise<unknown[]> }
}

export async function users(id: number) {
  // raw: the query builder cannot express a recursive CTE
  const tree = await prisma.$queryRaw`WITH RECURSIVE t AS (SELECT ${id}) SELECT * FROM t`
  const all = await prisma.user.findMany()

  const again = await prisma.$queryRaw`SELECT ${id}` // raw: the planner needs a literal here
  return [tree, all, again, Math.max(id, 0)]
}
