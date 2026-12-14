import { createPortal } from 'react-dom'

declare function Tooltip(props: { popover: JSX.Element; children: JSX.Element }): JSX.Element

export function SafeControls({ host, onOpen }: { host: HTMLElement; onOpen: (el: JSX.Element) => void }) {
  return (
    <div>
      <button type="button" onClick={() => onOpen(<button type="button">Modal</button>)}>
        Open
      </button>
      <Tooltip popover={<button type="button">Popover action</button>}>
        <button type="button">Trigger</button>
      </Tooltip>
      <button type="button">
        <span>Label</span>
        {createPortal(<button type="button">Portal button</button>, host)}
      </button>
      <button type="button">
        <svg>
          <a href="#icon">
            <path d="M0 0" />
          </a>
        </svg>
      </button>
    </div>
  )
}
