export function detach(target: EventTarget, onScroll: () => void) {
  target.removeEventListener('scroll', () => onScroll())
  // ^ invalid-dom-event-usage
}

export class Watcher {
  constructor(private readonly target: EventTarget) {}

  stop() {
    this.target.removeEventListener('resize', this.onResize.bind(this))
    // ^ invalid-dom-event-usage
  }

  onResize() {
    this.target.dispatchEvent(new Event('resized'))
  }
}
