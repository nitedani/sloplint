import express from 'express'

const app = express()

app.get('/proxy', async (req, res) => {
  const upstream = await fetch(`https://${String(req.query.host)}/status`)
  // ^ request-forgery
  res.status(upstream.status).end()
})

export default app
