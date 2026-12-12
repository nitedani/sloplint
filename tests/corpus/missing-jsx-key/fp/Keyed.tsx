import { Fragment } from 'react'

export function Terms({ terms }: { terms: { word: string; meaning: string }[] }) {
  return (
    <dl>
      {terms.map((term) => (
        <Fragment key={term.word}>
          <dt>{term.word}</dt>
          <dd>{term.meaning}</dd>
        </Fragment>
      ))}
    </dl>
  )
}
