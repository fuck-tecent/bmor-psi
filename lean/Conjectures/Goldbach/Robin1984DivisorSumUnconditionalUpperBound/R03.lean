import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Rows

namespace Robin1984
def robinFiniteRow03 : RobinFiniteRow where
  lo := (29149999 / 500000)
  hi := (47544747 / 500000)
  lambda := (3004424868557 / 1000000000000000)
  gainUpper := (767256912829 / 100000000000)
  heightMantissa := (30083315737470684755 / 18446744073709551616)
  logLoLower := (2032801029 / 500000000)
  logHiLower := (4554818489 / 1000000000)
  heightExponent := 116
  cuts := [76, 11, 5, 3, 2, 2, 2]

theorem robinFiniteRow03_checks : RobinFiniteRowChecks robinFiniteRow03 := by
  decide +kernel
end Robin1984
