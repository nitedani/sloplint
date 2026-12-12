import { useState } from 'react'

function useCredit() {
  const [author] = useState('')
  const [reviewer] = useState('')
  const [publisher] = useState('')
  const [language] = useState('')
  const [region] = useState('')
  return { author, reviewer, publisher, language, region }
}

export function Editor() {
  const [title] = useState('')
  const [subtitle] = useState('')
  const [category] = useState('')
  const [description] = useState('')
  const [notes] = useState('')
  const { author, reviewer, publisher, language, region } = useCredit()
  return <p>{title}{subtitle}{category}{description}{notes}{author}{reviewer}{publisher}{language}{region}</p>
}
