declare const prisma: {
  $queryRaw(strings: TemplateStringsArray, ...values: unknown[]): Promise<unknown>
  $executeRawUnsafe(query: string): Promise<number>
}
declare function sql(strings: TemplateStringsArray, ...values: unknown[]): string

export async function users(id: number) {
  const rows = await prisma.$queryRaw`SELECT * FROM users WHERE id = ${id}`
  // ^ raw-sql
  await prisma.$executeRawUnsafe('VACUUM')
  // ^ raw-sql
  return [rows, sql`SELECT 1`]
  // ^ raw-sql
}
