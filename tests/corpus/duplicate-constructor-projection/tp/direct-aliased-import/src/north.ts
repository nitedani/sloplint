import { TransportClient } from './client';

export function makeNorth(endpoint: string | undefined) {
  return new TransportClient({ endpoint: endpoint ?? 'https://north.example', timeoutMs: 5000 });
}
