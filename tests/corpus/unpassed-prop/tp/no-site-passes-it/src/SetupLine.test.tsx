import { render } from '@testing-library/react'
import { SetupLine } from './SetupLine'

test('shows the label', () => {
  expect(render(<SetupLine label="Plugins" />).container.textContent).toContain('Plugins')
})
