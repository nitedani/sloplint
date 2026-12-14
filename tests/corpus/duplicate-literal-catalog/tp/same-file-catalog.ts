const regionCodes = ['us-east', 'eu-west', 'ap-south'] as const;

export type RegionCode = 'us-east' | 'eu-west' | 'ap-south';
// ^ duplicate-literal-catalog

export function pickRegion(region: RegionCode): string {
  return regionCodes.find((entry) => entry === region) ?? region;
}
