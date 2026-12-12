import express from 'express'

const app = express()

app.get('/search', (req, res) => {
  const pattern = new RegExp(String(req.query.q), 'i')
  // ^ unsafe-dynamic-regexp
  res.json(['a', 'b'].filter((name) => pattern.test(name)))
})

export default app
