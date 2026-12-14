import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Rows

namespace Robin1984
def robinFiniteRow08 : RobinFiniteRow where
  lo := (464815043 / 1000000)
  hi := (130165559 / 200000)
  lambda := (70868018799 / 250000000000000)
  gainUpper := (11213775422259 / 1000000000000)
  heightMantissa := (31050297113955205021 / 18446744073709551616)
  logLoLower := (383852473 / 62500000)
  logHiLower := (3239122541 / 500000000)
  heightExponent := 811
  cuts := [557, 31, 11, 6, 4, 3, 2, 2, 2, 2, 2]

theorem robinFiniteRow08_checks : RobinFiniteRowChecks robinFiniteRow08 := by
  decide +kernel
end Robin1984
