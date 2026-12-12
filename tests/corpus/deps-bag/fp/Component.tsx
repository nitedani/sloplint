import { avatar, badge, card, icon, link, title } from '@acme/parts'

export interface Props {
  avatar?: typeof avatar
  badge?: typeof badge
  card?: typeof card
  icon?: typeof icon
  link?: typeof link
  title?: typeof title
}

export function Profile(props: Props = {}) {
  const A = props.avatar ?? avatar
  const B = props.badge ?? badge
  const C = props.card ?? card
  const I = props.icon ?? icon
  const L = props.link ?? link
  const T = props.title ?? title
  return <div>{[A, B, C, I, L, T].length}</div>
}
