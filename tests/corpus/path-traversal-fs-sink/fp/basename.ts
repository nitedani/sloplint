import { readFileSync } from 'node:fs'
import { basename, join, resolve, sep } from 'node:path'
import express from 'express'

const app = express()
const ROOT = resolve('/srv/files')

app.get('/files/:name', (req, res) => {
  res.send(readFileSync(join(ROOT, basename(req.params.name)), 'utf8'))
})

app.get('/nested/*', (req, res) => {
  const file = resolve(ROOT, req.params[0] ?? '')
  if (!file.startsWith(ROOT + sep)) {
    res.status(404).end()
    return
  }
  res.send(readFileSync(file, 'utf8'))
})

export default app
