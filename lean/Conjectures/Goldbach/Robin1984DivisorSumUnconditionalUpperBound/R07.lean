import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Rows

namespace Robin1984
def robinFiniteRow07 : RobinFiniteRow where
  lo := (163594351 / 500000)
  hi := (464815043 / 1000000)
  lambda := (422180858753 / 1000000000000000)
  gainUpper := (5297643593427 / 500000000000)
  heightMantissa := (30938683420670908437 / 18446744073709551616)
  logLoLower := (5790537073 / 1000000000)
  logHiLower := (383852473 / 62500000)
  heightExponent := 575
  cuts := [395, 26, 9, 5, 4, 3, 2, 2, 2, 2]

theorem robinFiniteRow07_checks : RobinFiniteRowChecks robinFiniteRow07 := by
  decide +kernel
end Robin1984
