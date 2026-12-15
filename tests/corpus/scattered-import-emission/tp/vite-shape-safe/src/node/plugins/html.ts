export function injectHtmlImport(url: string, js: string): string {
  let out = js;
  out += `\nimport ${JSON.stringify(url)}`;
  return out;
}
