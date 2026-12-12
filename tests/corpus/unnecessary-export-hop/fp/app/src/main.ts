import { type Price, total } from './cart'

const prices: Price[] = [{ amount: 1 }]
console.info(total(prices))
