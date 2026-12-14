import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.P00
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.P01
namespace Robin1984

def robinFiniteRow12 : RobinFiniteRow where
  lo := (63176719 / 40000)
  hi := (2035337871 / 1000000)
  lambda := (73775311097 / 1000000000000000)
  gainUpper := (6672846362753 / 500000000000)
  heightMantissa := (19729626364661406045 / 18446744073709551616)
  logLoLower := (3682405843 / 500000000)
  logHiLower := (7618417113 / 1000000000)
  heightExponent := 2642
  cuts := [1806, 57, 16, 8, 5, 4, 3, 3, 2, 2, 2, 2, 2]

def robinFiniteRow12Blocks : List RobinPrimeProductBlock := [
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
  robinPrimeBlock011,
  robinPrimeBlock012,
  robinPrimeBlock013]

theorem robinFiniteRow12Blocks_checks :
    forall b, Membership.mem robinFiniteRow12Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow12Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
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
  . exact robinPrimeBlock012_checks
  . exact robinPrimeBlock013_checks

theorem robinFiniteRow12_products : RobinFiniteProductChecks robinFiniteRow12 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 1806) (tail := [57, 16, 8, 5, 4, 3, 3, 2, 2, 2, 2, 2]) (bs := robinFiniteRow12Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow12Blocks_checks
  . decide +kernel

theorem robinFiniteRow12_checks : RobinFiniteRowChecks robinFiniteRow12 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow12_products
    . decide +kernel

end Robin1984
