import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Rows

namespace Robin1984
def robinFiniteRow09 : RobinFiniteRow where
  lo := (130165559 / 200000)
  hi := (893036263 / 1000000)
  lambda := (38967393937 / 200000000000000)
  gainUpper := (11822336604089 / 1000000000000)
  heightMantissa := (33931930940556882121 / 18446744073709551616)
  logLoLower := (3239122541 / 500000000)
  logHiLower := (6794627187 / 1000000000)
  heightExponent := 1136
  cuts := [771, 37, 12, 6, 4, 3, 3, 2, 2, 2, 2]

theorem robinFiniteRow09_checks : RobinFiniteRowChecks robinFiniteRow09 := by
  decide +kernel
end Robin1984
