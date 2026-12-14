import { Client } from './client';

export function makeC(baseUrl: string | undefined, model: string) {
  return new Client({ apiKey: 'local', baseUrl: baseUrl ?? 'http://localhost:8080' }, model);
}
