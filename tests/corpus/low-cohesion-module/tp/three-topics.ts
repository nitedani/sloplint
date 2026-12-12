export const VERSION = 1
// ^ low-cohesion-module

function revenueStep(values: number[]): number {
  let total = 0
  total += (values[0] ?? 0) * 2
  total += (values[1] ?? 0) * 3
  total += (values[2] ?? 0) * 4
  total += (values[3] ?? 0) * 5
  total += (values[4] ?? 0) * 6
  total += (values[5] ?? 0) * 7
  total += (values[6] ?? 0) * 8
  total += (values[7] ?? 0) * 9
  total += (values[8] ?? 0) * 10
  total += (values[9] ?? 0) * 11
  total += (values[10] ?? 0) * 12
  total += (values[11] ?? 0) * 13
  total += (values[12] ?? 0) * 14
  total += (values[13] ?? 0) * 15
  total += (values[14] ?? 0) * 16
  total += (values[15] ?? 0) * 17
  total += (values[16] ?? 0) * 18
  total += (values[17] ?? 0) * 19
  total += (values[18] ?? 0) * 20
  total += (values[19] ?? 0) * 21
  total += (values[20] ?? 0) * 22
  total += (values[21] ?? 0) * 23
  total += (values[22] ?? 0) * 24
  total += (values[23] ?? 0) * 25
  total += (values[24] ?? 0) * 26
  total += (values[25] ?? 0) * 27
  total += (values[26] ?? 0) * 28
  total += (values[27] ?? 0) * 29
  total += (values[28] ?? 0) * 30
  total += (values[29] ?? 0) * 31
  total += (values[30] ?? 0) * 32
  total += (values[31] ?? 0) * 33
  total += (values[32] ?? 0) * 34
  total += (values[33] ?? 0) * 35
  total += (values[34] ?? 0) * 36
  total += (values[35] ?? 0) * 37
  total += (values[36] ?? 0) * 38
  total += (values[37] ?? 0) * 39
  total += (values[38] ?? 0) * 40
  total += (values[39] ?? 0) * 41
  total += (values[40] ?? 0) * 42
  total += (values[41] ?? 0) * 43
  total += (values[42] ?? 0) * 44
  total += (values[43] ?? 0) * 45
  total += (values[44] ?? 0) * 46
  total += (values[45] ?? 0) * 47
  total += (values[46] ?? 0) * 48
  total += (values[47] ?? 0) * 49
  total += (values[48] ?? 0) * 50
  total += (values[49] ?? 0) * 51
  total += (values[50] ?? 0) * 52
  total += (values[51] ?? 0) * 53
  total += (values[52] ?? 0) * 54
  total += (values[53] ?? 0) * 55
  total += (values[54] ?? 0) * 56
  total += (values[55] ?? 0) * 57
  total += (values[56] ?? 0) * 58
  total += (values[57] ?? 0) * 59
  total += (values[58] ?? 0) * 60
  total += (values[59] ?? 0) * 61
  total += (values[60] ?? 0) * 62
  total += (values[61] ?? 0) * 63
  total += (values[62] ?? 0) * 64
  total += (values[63] ?? 0) * 65
  total += (values[64] ?? 0) * 66
  total += (values[65] ?? 0) * 67
  total += (values[66] ?? 0) * 68
  total += (values[67] ?? 0) * 69
  total += (values[68] ?? 0) * 70
  total += (values[69] ?? 0) * 71
  return total
}

export function revenue(values: number[]): number {
  return Math.round(revenueStep(values) * 100) / 100
}

function latencyStep(values: number[]): number {
  let total = 0
  total += (values[0] ?? 0) * 2
  total += (values[1] ?? 0) * 3
  total += (values[2] ?? 0) * 4
  total += (values[3] ?? 0) * 5
  total += (values[4] ?? 0) * 6
  total += (values[5] ?? 0) * 7
  total += (values[6] ?? 0) * 8
  total += (values[7] ?? 0) * 9
  total += (values[8] ?? 0) * 10
  total += (values[9] ?? 0) * 11
  total += (values[10] ?? 0) * 12
  total += (values[11] ?? 0) * 13
  total += (values[12] ?? 0) * 14
  total += (values[13] ?? 0) * 15
  total += (values[14] ?? 0) * 16
  total += (values[15] ?? 0) * 17
  total += (values[16] ?? 0) * 18
  total += (values[17] ?? 0) * 19
  total += (values[18] ?? 0) * 20
  total += (values[19] ?? 0) * 21
  total += (values[20] ?? 0) * 22
  total += (values[21] ?? 0) * 23
  total += (values[22] ?? 0) * 24
  total += (values[23] ?? 0) * 25
  total += (values[24] ?? 0) * 26
  total += (values[25] ?? 0) * 27
  total += (values[26] ?? 0) * 28
  total += (values[27] ?? 0) * 29
  total += (values[28] ?? 0) * 30
  total += (values[29] ?? 0) * 31
  total += (values[30] ?? 0) * 32
  total += (values[31] ?? 0) * 33
  total += (values[32] ?? 0) * 34
  total += (values[33] ?? 0) * 35
  total += (values[34] ?? 0) * 36
  total += (values[35] ?? 0) * 37
  total += (values[36] ?? 0) * 38
  total += (values[37] ?? 0) * 39
  total += (values[38] ?? 0) * 40
  total += (values[39] ?? 0) * 41
  total += (values[40] ?? 0) * 42
  total += (values[41] ?? 0) * 43
  total += (values[42] ?? 0) * 44
  total += (values[43] ?? 0) * 45
  total += (values[44] ?? 0) * 46
  total += (values[45] ?? 0) * 47
  total += (values[46] ?? 0) * 48
  total += (values[47] ?? 0) * 49
  total += (values[48] ?? 0) * 50
  total += (values[49] ?? 0) * 51
  total += (values[50] ?? 0) * 52
  total += (values[51] ?? 0) * 53
  total += (values[52] ?? 0) * 54
  total += (values[53] ?? 0) * 55
  total += (values[54] ?? 0) * 56
  total += (values[55] ?? 0) * 57
  total += (values[56] ?? 0) * 58
  total += (values[57] ?? 0) * 59
  total += (values[58] ?? 0) * 60
  total += (values[59] ?? 0) * 61
  total += (values[60] ?? 0) * 62
  total += (values[61] ?? 0) * 63
  total += (values[62] ?? 0) * 64
  total += (values[63] ?? 0) * 65
  total += (values[64] ?? 0) * 66
  total += (values[65] ?? 0) * 67
  total += (values[66] ?? 0) * 68
  total += (values[67] ?? 0) * 69
  total += (values[68] ?? 0) * 70
  total += (values[69] ?? 0) * 71
  return total
}

export function latency(values: number[]): number {
  return Math.round(latencyStep(values) * 100) / 100
}

function storageStep(values: number[]): number {
  let total = 0
  total += (values[0] ?? 0) * 2
  total += (values[1] ?? 0) * 3
  total += (values[2] ?? 0) * 4
  total += (values[3] ?? 0) * 5
  total += (values[4] ?? 0) * 6
  total += (values[5] ?? 0) * 7
  total += (values[6] ?? 0) * 8
  total += (values[7] ?? 0) * 9
  total += (values[8] ?? 0) * 10
  total += (values[9] ?? 0) * 11
  total += (values[10] ?? 0) * 12
  total += (values[11] ?? 0) * 13
  total += (values[12] ?? 0) * 14
  total += (values[13] ?? 0) * 15
  total += (values[14] ?? 0) * 16
  total += (values[15] ?? 0) * 17
  total += (values[16] ?? 0) * 18
  total += (values[17] ?? 0) * 19
  total += (values[18] ?? 0) * 20
  total += (values[19] ?? 0) * 21
  total += (values[20] ?? 0) * 22
  total += (values[21] ?? 0) * 23
  total += (values[22] ?? 0) * 24
  total += (values[23] ?? 0) * 25
  total += (values[24] ?? 0) * 26
  total += (values[25] ?? 0) * 27
  total += (values[26] ?? 0) * 28
  total += (values[27] ?? 0) * 29
  total += (values[28] ?? 0) * 30
  total += (values[29] ?? 0) * 31
  total += (values[30] ?? 0) * 32
  total += (values[31] ?? 0) * 33
  total += (values[32] ?? 0) * 34
  total += (values[33] ?? 0) * 35
  total += (values[34] ?? 0) * 36
  total += (values[35] ?? 0) * 37
  total += (values[36] ?? 0) * 38
  total += (values[37] ?? 0) * 39
  total += (values[38] ?? 0) * 40
  total += (values[39] ?? 0) * 41
  total += (values[40] ?? 0) * 42
  total += (values[41] ?? 0) * 43
  total += (values[42] ?? 0) * 44
  total += (values[43] ?? 0) * 45
  total += (values[44] ?? 0) * 46
  total += (values[45] ?? 0) * 47
  total += (values[46] ?? 0) * 48
  total += (values[47] ?? 0) * 49
  total += (values[48] ?? 0) * 50
  total += (values[49] ?? 0) * 51
  total += (values[50] ?? 0) * 52
  total += (values[51] ?? 0) * 53
  total += (values[52] ?? 0) * 54
  total += (values[53] ?? 0) * 55
  total += (values[54] ?? 0) * 56
  total += (values[55] ?? 0) * 57
  total += (values[56] ?? 0) * 58
  total += (values[57] ?? 0) * 59
  total += (values[58] ?? 0) * 60
  total += (values[59] ?? 0) * 61
  total += (values[60] ?? 0) * 62
  total += (values[61] ?? 0) * 63
  total += (values[62] ?? 0) * 64
  total += (values[63] ?? 0) * 65
  total += (values[64] ?? 0) * 66
  total += (values[65] ?? 0) * 67
  total += (values[66] ?? 0) * 68
  total += (values[67] ?? 0) * 69
  total += (values[68] ?? 0) * 70
  total += (values[69] ?? 0) * 71
  return total
}

export function storage(values: number[]): number {
  return Math.round(storageStep(values) * 100) / 100
}
