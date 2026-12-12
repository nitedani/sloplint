export const Card = () => <div className="flex w-[13px] p-2">card</div>
// ^ tailwind-arbitrary-px
export const Label = ({ wide }: { wide: boolean }) => <span className={`text-sm ${wide ? 'max-w-[480px]' : 'max-w-sm'}`} />
// ^ tailwind-arbitrary-px
export const Badge = () => <i class={`h-[1.5px] w-full`} />
// ^ tailwind-arbitrary-px
