export function player(): { toggleMute: () => void; pause: () => void; resume: () => void; describe: () => string } {
  let muted = false
  let paused = false
  return {
    toggleMute: () => {
      muted = !muted
    },
    pause: () => {
      paused = true
    },
    resume: () => {
      paused = false
    },
    describe: () => `${muted} ${paused}`,
  }
}
