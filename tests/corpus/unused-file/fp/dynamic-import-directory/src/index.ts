export const load = (name: string) => import(`./plugins/${name}.ts`)
