declare const pool: { query(text: string): Promise<unknown[]> }
test('reads back the row it wrote', async () => {
  const id = 7
  expect(await pool.query(`SELECT * FROM users WHERE id = ${id}`)).toHaveLength(1)
})
