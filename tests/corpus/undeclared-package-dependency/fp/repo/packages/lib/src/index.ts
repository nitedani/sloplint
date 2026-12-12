import colors from 'picocolors'
import type { Node } from 'estree'
import type { Plugin } from 'vite'
import routes from 'virtual:routes'
import { self } from 'lib/self'

export const paint = (text: string): string => colors.bold(text)
export const count = (node: Node, plugin: Plugin): number => [node, plugin, routes, self].length
