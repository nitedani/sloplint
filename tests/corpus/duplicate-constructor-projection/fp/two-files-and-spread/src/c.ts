import { Client } from './client';

export function makeC(apiKey: string, baseUrl: string | undefined, headers: Record<string, string> | undefined, model: string) {
  return new Client({ apiKey, baseUrl, ...(headers ? { headers } : {}) }, model);
}
