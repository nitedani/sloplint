declare function render(html: string, hydrate: boolean, stream: boolean): string
export const page = render('<p></p>', true, false)
// ^ boolean-positional-args
