import { PrismaClient } from '@prisma/client'
import type { Node } from 'estree'
import { Settings, type Doc } from './types'

declare const prisma: PrismaClient
declare const counts: { _count: number }

export function totals(node: Node, row: { _count: { posts: number } }, doc: Doc) {
  const module = { __esModule: true, _: 1 }
  return [prisma._count, node._start, row._count.posts, counts._count, module.__esModule, module._, doc.__typename, Settings._version]
}
