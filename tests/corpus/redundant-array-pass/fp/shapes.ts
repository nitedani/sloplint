type Node = { children: Node[][] }
declare const $: (selector: string) => { filter(f: (i: number) => boolean): { length: number } }

export function deep(nodes: Node[]) {
  return [nodes.map((n) => n.children).flat(2), nodes.map((n) => n.children).flat(Infinity)]
}

export function picked() {
  return $('li').filter((i) => i > 1).length > 0
}

export function maybeEmpty(nodes: Node[] | undefined) {
  return nodes?.filter((n) => n.children.length > 0).length === 0
}

export function typed(values: (string | number)[]) {
  return values.filter<string>((v): v is string => typeof v === 'string').length > 0
}

export function reused(nodes: Node[]) {
  const full = nodes.filter((n) => n.children.length > 0)
  return { any: full.length > 0, count: full.length }
}

export function many(nodes: Node[]) {
  return nodes.filter((n) => n.children.length > 0).length > 1
}
