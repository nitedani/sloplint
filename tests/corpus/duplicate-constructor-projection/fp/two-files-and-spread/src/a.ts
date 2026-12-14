import { Client } from './client';

export function makeA(apiKey: string, baseUrl: string | undefined, model: string) {
  return new Client({ apiKey, baseUrl: baseUrl ?? 'https://a.example' }, model);
}
