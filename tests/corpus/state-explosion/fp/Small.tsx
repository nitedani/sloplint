import { useState } from 'react'

export function Editor() {
  const [title] = useState('')
  const [subtitle] = useState('')
  const [category] = useState('')
  const [description] = useState('')
  const [notes] = useState('')
  const [author] = useState('')
  const [reviewer] = useState('')
  const [language] = useState('')
  return <p>{title}{subtitle}{category}{description}{notes}{author}{reviewer}{language}</p>
}
