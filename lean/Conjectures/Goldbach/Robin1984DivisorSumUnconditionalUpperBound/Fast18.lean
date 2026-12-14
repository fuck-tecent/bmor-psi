import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.P00
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.P01
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.P02
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.P03
namespace Robin1984

def robinFiniteRow18 : RobinFiniteRow where
  lo := (3045165617 / 500000)
  hi := (458996953 / 62500)
  lambda := (16893531041 / 1000000000000000)
  gainUpper := (392261124867 / 25000000000)
  heightMantissa := (14408981146089932433 / 9223372036854775808)
  logLoLower := (2178614437 / 250000000)
  logHiLower := (2225408073 / 250000000)
  heightExponent := 9763
  cuts := [6716, 111, 25, 12, 7, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2]

def robinFiniteRow18Blocks : List RobinPrimeProductBlock := [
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
  robinPrimeBlock013,
  robinPrimeBlock014,
  robinPrimeBlock015,
  robinPrimeBlock016,
  robinPrimeBlock017,
  robinPrimeBlock018,
  robinPrimeBlock019,
  robinPrimeBlock020,
  robinPrimeBlock021,
  robinPrimeBlock022,
  robinPrimeBlock023,
  robinPrimeBlock024]

theorem robinFiniteRow18Blocks_checks :
    forall b, Membership.mem robinFiniteRow18Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow18Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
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
  . exact robinPrimeBlock014_checks
  . exact robinPrimeBlock015_checks
  . exact robinPrimeBlock016_checks
  . exact robinPrimeBlock017_checks
  . exact robinPrimeBlock018_checks
  . exact robinPrimeBlock019_checks
  . exact robinPrimeBlock020_checks
  . exact robinPrimeBlock021_checks
  . exact robinPrimeBlock022_checks
  . exact robinPrimeBlock023_checks
  . exact robinPrimeBlock024_checks

theorem robinFiniteRow18_products : RobinFiniteProductChecks robinFiniteRow18 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 6716) (tail := [111, 25, 12, 7, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow18Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow18Blocks_checks
  . decide +kernel

theorem robinFiniteRow18_checks : RobinFiniteRowChecks robinFiniteRow18 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow18_products
    . decide +kernel

end Robin1984
