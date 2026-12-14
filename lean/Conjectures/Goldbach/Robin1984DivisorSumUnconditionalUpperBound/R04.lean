import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Rows

namespace Robin1984
def robinFiniteRow04 : RobinFiniteRow where
  lo := (47544747 / 500000)
  hi := (146801491 / 1000000)
  lambda := (1724212981141 / 1000000000000000)
  gainUpper := (1700882877263 / 200000000000)
  heightMantissa := (24680549958221430113 / 18446744073709551616)
  logLoLower := (4554818489 / 1000000000)
  logHiLower := (4989081271 / 1000000000)
  heightExponent := 182
  cuts := [120, 14, 6, 4, 3, 2, 2, 2]

theorem robinFiniteRow04_checks : RobinFiniteRowChecks robinFiniteRow04 := by
  decide +kernel
end Robin1984
