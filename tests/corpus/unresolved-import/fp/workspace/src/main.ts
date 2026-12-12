import { readFileSync } from 'node:fs'
import path from 'path'
import { z } from 'zod'
import { Button } from '@acme/ui'
import { Button as Again } from '@acme/ui/button'
import { theme } from '@/theme'
import data from './data.json'
import './app.css'

export async function load(name: string) {
  const local = await import('./theme.js')
  const chosen = await import(`./${name}.ts`)
  return [readFileSync, path, z, Button, Again, theme, data, local, chosen]
}
