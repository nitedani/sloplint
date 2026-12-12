const steps = ['Plan', 'Build', 'Ship']

export function Steps() {
  return <ol>{steps.filter((s) => s !== 'Build').map((step, i) => <li key={i}>{step}</li>)}</ol>
}
