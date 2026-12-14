import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Rows

namespace Robin1984
def robinFiniteRow02 : RobinFiniteRow where
  lo := (35788699 / 1000000)
  hi := (29149999 / 500000)
  lambda := (5519615043151 / 1000000000000000)
  gainUpper := (3371325800503 / 500000000000)
  heightMantissa := (6181604729214089175 / 4611686018427387904)
  logLoLower := (894408043 / 250000000)
  logHiLower := (2032801029 / 500000000)
  heightExponent := 69
  cuts := [46, 8, 4, 3, 2, 2, 2]

theorem robinFiniteRow02_checks : RobinFiniteRowChecks robinFiniteRow02 := by
  decide +kernel
end Robin1984
