import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Rows

namespace Robin1984
def robinFiniteRow06 : RobinFiniteRow where
  lo := (111686563 / 500000)
  hi := (163594351 / 500000)
  lambda := (80829194299 / 125000000000000)
  gainUpper := (9985855626483 / 1000000000000)
  heightMantissa := (9719554276707939449 / 9223372036854775808)
  logLoLower := (2704421791 / 500000000)
  logHiLower := (5790537073 / 1000000000)
  heightExponent := 412
  cuts := [274, 21, 8, 5, 3, 3, 2, 2, 2, 2]

theorem robinFiniteRow06_checks : RobinFiniteRowChecks robinFiniteRow06 := by
  decide +kernel
end Robin1984
