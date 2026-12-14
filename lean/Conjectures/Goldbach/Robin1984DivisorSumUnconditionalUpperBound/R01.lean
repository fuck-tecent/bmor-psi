import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Rows

namespace Robin1984
def robinFiniteRow01 : RobinFiniteRow where
  lo := (22117363 / 1000000)
  hi := (35788699 / 1000000)
  lambda := (2565510579241 / 250000000000000)
  gainUpper := (5692332166421 / 1000000000000)
  heightMantissa := (5019589575 / 4294967296)
  logLoLower := (619272591 / 200000000)
  logHiLower := (894408043 / 250000000)
  heightExponent := 38
  cuts := [28, 6, 3, 2, 2, 2]

theorem robinFiniteRow01_checks : RobinFiniteRowChecks robinFiniteRow01 := by
  decide +kernel
end Robin1984
