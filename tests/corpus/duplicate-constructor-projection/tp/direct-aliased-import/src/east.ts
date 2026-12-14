import { TransportClient as Client } from './client';
// ^ import-alias

export function makeEast(endpoint: string | undefined) {
  return new Client({ endpoint: endpoint ?? 'https://east.example', timeoutMs: 3000 });
  // ^ duplicate-constructor-projection
}
