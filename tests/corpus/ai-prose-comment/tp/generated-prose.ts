// Ensure the cache is robust against concurrent writers.
// ^ ai-prose-comment
export const cache = new Map<string, string>()
