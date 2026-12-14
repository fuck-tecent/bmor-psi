import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.P00
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.P01
namespace Robin1984

def robinFiniteRow10 : RobinFiniteRow where
  lo := (893036263 / 1000000)
  hi := (240770673 / 200000)
  lambda := (137136588803 / 1000000000000000)
  gainUpper := (2474097213021 / 200000000000)
  heightMantissa := (15720314978617663807 / 9223372036854775808)
  logLoLower := (6794627187 / 1000000000)
  logHiLower := (7093282827 / 1000000000)
  heightExponent := 1540
  cuts := [1048, 43, 13, 7, 5, 3, 3, 2, 2, 2, 2, 2]

def robinFiniteRow10Blocks : List RobinPrimeProductBlock := [
  robinPrimeBlock000,
  robinPrimeBlock001,
  robinPrimeBlock002,
  robinPrimeBlock003,
  robinPrimeBlock004,
  robinPrimeBlock005,
  robinPrimeBlock006,
  robinPrimeBlock007,
  robinPrimeBlock008,
  robinPrimeBlock009,
  robinPrimeBlock010,
  robinPrimeBlock011]

theorem robinFiniteRow10Blocks_checks :
    forall b, Membership.mem robinFiniteRow10Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow10Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  all_goals subst b
  . exact robinPrimeBlock000_checks
  . exact robinPrimeBlock001_checks
  . exact robinPrimeBlock002_checks
  . exact robinPrimeBlock003_checks
  . exact robinPrimeBlock004_checks
  . exact robinPrimeBlock005_checks
  . exact robinPrimeBlock006_checks
  . exact robinPrimeBlock007_checks
  . exact robinPrimeBlock008_checks
  . exact robinPrimeBlock009_checks
  . exact robinPrimeBlock010_checks
  . exact robinPrimeBlock011_checks

theorem robinFiniteRow10_products : RobinFiniteProductChecks robinFiniteRow10 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 1048) (tail := [43, 13, 7, 5, 3, 3, 2, 2, 2, 2, 2]) (bs := robinFiniteRow10Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow10Blocks_checks
  . decide +kernel

theorem robinFiniteRow10_checks : RobinFiniteRowChecks robinFiniteRow10 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow10_products
    . decide +kernel

end Robin1984
