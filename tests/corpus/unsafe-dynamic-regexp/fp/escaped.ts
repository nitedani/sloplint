import express from 'express'

const app = express()

function escapeRegExp(text: string): string {
  return text.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')
}

app.get('/search', (req, res) => {
  const pattern = new RegExp(escapeRegExp(String(req.query.q)), 'i')
  res.json(['a', 'b'].filter((name) => pattern.test(name)))
})

export function words(list: string[]): RegExp {
  return new RegExp(list.join('|'))
}

export default app
