import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Rows

namespace Robin1984
def robinFiniteRow05 : RobinFiniteRow where
  lo := (146801491 / 1000000)
  hi := (111686563 / 500000)
  lambda := (8278925801 / 8000000000000)
  gainUpper := (4630388083099 / 500000000000)
  heightMantissa := (12659228613027413269 / 9223372036854775808)
  logLoLower := (4989081271 / 1000000000)
  logHiLower := (2704421791 / 500000000)
  heightExponent := 277
  cuts := [184, 17, 7, 4, 3, 2, 2, 2, 2]

theorem robinFiniteRow05_checks : RobinFiniteRowChecks robinFiniteRow05 := by
  decide +kernel
end Robin1984
