export interface ClientConfig {
  apiKey: string;
  baseUrl?: string;
  headers?: Record<string, string>;
}

export class Client {
  constructor(
    public readonly config: ClientConfig,
    public readonly model: string,
  ) {}
}
