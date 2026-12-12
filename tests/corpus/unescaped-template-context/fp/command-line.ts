export function codexArgs(roots: string[], effort: string): string[] {
  return ['-c', `sandbox_workspace_write.writable_roots=${JSON.stringify(roots)}`, '-c', `model_reasoning_effort=${JSON.stringify(effort)}`]
}

export function nodeEnv(env: string): string {
  return `process.env.NODE_ENV===${JSON.stringify(env)}`
}
