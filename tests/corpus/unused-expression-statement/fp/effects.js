export function reflow(element, ready, run) {
  element.offsetHeight
  ready && run()
  void run()
}
