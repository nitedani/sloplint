export interface TransportOptions {
  endpoint: string;
  timeoutMs: number;
}

export class TransportClient {
  constructor(public readonly opts: TransportOptions) {}
}
