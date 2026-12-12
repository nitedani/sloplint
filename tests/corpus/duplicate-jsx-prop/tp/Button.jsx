export function Button({ label }) {
  return <button className="primary" className="large">{label}</button>
  // ^ duplicate-jsx-prop
}
