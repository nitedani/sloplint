import { readFileSync } from 'node:fs'
import { join } from 'node:path'
import express from 'express'

const app = express()

app.get('/files/:name', (req, res) => {
  res.send(readFileSync(join('/srv/files', req.params.name), 'utf8'))
  // ^ path-traversal-fs-sink
})

export default app
