import { TransportClient } from './client';

export function makeWest(endpoint: string, timeoutMs: number) {
  return new TransportClient({ endpoint, timeoutMs });
}
