import { useState } from 'react'

export function Form({ fields }: { fields: string[] }) {
  const Field = ({ name }: { name: string }) => {
    // ^ unstable-nested-component
    const [value, setValue] = useState('')
    return <input name={name} value={value} onChange={(e) => setValue(e.target.value)} />
  }
  return <form>{fields.map((name) => <Field key={name} name={name} />)}</form>
}
