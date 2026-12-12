declare function render(html: string, options: { hydrate: boolean; stream: boolean }): string
export const page = render('<p></p>', { hydrate: true, stream: false })
declare function toggle(on: boolean): void
toggle(true)
