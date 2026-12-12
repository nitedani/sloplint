declare const app: { get(path: string, handler: (req: { query: { strict?: string } }, res: { json(v: unknown): void }) => void): void }
declare const items: Array<{ kind: string; parts: number[] }>
app.get('/plan', (req, res) => {
  // ^ cognitive-complexity
  const strict = req.query.strict === '1'
    let total = 0
    for (const item of items) {
      if (item.kind === 'a') {
        for (const part of item.parts) {
          if (part > 10 && strict) {
            total += part
          } else if (part > 5 || !strict) {
            total -= part
          } else {
            total += 1
          }
        }
      } else if (item.kind === 'b') {
        while (total > 100) {
          total = total > 1000 ? total / 10 : total - 1
        }
      }
    }
    res.json(total)
})
