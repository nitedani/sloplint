import { useState } from 'react'

export function Editor() {
  // ^ state-explosion
  const [title] = useState('')
  const [subtitle] = useState('')
  const [category] = useState('')
  const [description] = useState('')
  const [notes] = useState('')
  const [author] = useState('')
  const [reviewer] = useState('')
  const [language] = useState('')
  const [region] = useState('')
  return <p>{title}{subtitle}{category}{description}{notes}{author}{reviewer}{language}{region}</p>
}
