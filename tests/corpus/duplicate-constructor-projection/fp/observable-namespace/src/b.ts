import { Client } from './client';

export function makeB(apiKey: string, baseUrl: string | undefined, model: string) {
  return new Client({ apiKey, baseUrl }, model);
}
