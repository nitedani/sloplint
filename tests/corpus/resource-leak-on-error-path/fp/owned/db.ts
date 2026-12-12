export declare function connect(): Promise<{ query(sql: string): Promise<unknown>; release(): void }>
