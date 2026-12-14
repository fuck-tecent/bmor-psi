import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Rows

namespace Robin1984
def robinFiniteRow00 : RobinFiniteRow where
  lo := (336 / 25)
  hi := (22117363 / 1000000)
  lambda := (9771914406623 / 500000000000000)
  gainUpper := (5141587823941 / 1000000000000)
  heightMantissa := (11486475 / 8388608)
  logLoLower := (1299117667 / 500000000)
  logHiLower := (619272591 / 200000000)
  heightExponent := 28
  cuts := [17, 5, 3, 2, 2]

theorem robinFiniteRow00_checks : RobinFiniteRowChecks robinFiniteRow00 := by
  decide +kernel
end Robin1984
