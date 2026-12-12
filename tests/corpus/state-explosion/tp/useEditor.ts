import React, { useState as state } from 'react'
// ^ import-alias

export function useEditor() {
  // ^ state-explosion
  const [title] = state('')
  const [subtitle] = React.useState('')
  const [category] = state('')
  const [description] = state('')
  const [notes] = state('')
  const [author] = state('')
  const [reviewer] = state('')
  const [language] = state('')
  const [region] = React.useReducer((text: string) => text.trim(), '')
  return { title, subtitle, category, description, notes, author, reviewer, language, region }
}
