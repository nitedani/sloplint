import express from 'express'

const app = express()

app.get('/search', async (req, res) => {
  const [found, user] = await Promise.all([
    fetch(`https://api.example.com/search?q=${encodeURIComponent(String(req.query.q))}`),
    fetch(`https://api.example.com/users/${String(req.params.id)}`),
  ])
  res.json({ found: found.status, user: user.status })
})

export default app
