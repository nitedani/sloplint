export const city = (user?: { address?: { city: string } }) => user && user.address && user.address.city
// ^ optional-chain-opportunity
