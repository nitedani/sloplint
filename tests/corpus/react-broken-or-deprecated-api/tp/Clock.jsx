import { Component } from 'react'

export class Clock extends Component {
  componentWillMount() {
    // ^ react-broken-or-deprecated-api
    this.started = Date.now()
  }

  render() {
    return <p>{this.started}</p>
  }
}
