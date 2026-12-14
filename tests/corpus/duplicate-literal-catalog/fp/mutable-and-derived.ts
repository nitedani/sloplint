const mutableList = ['m-one', 'm-two'];
export type MutableModel = 'm-one' | 'm-two';

const derivedList = ['d-one', 'd-two'] as const;
export type DerivedModel = (typeof derivedList)[number] | (string & {});

const twinA = ['t-one', 't-two'] as const;
const twinB = ['t-one', 't-two'] as const;
export type AmbiguousTwin = 't-one' | 't-two';

export function inspectCatalogs(a: MutableModel, b: DerivedModel, c: AmbiguousTwin): string {
  return [mutableList[0], derivedList[0], twinA[0], twinB[0], a, b, c].join(':');
}
