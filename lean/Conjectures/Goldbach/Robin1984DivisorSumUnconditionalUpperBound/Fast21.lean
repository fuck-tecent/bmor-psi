import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.P00
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.P01
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.P02
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.P03
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.P04
namespace Robin1984

def robinFiniteRow21 : RobinFiniteRow where
  lo := (10433152137 / 1000000)
  hi := (12279993269 / 1000000)
  lambda := (2357543377 / 250000000000000)
  gainUpper := (16624666370647 / 1000000000000)
  heightMantissa := (24285045387506838059 / 18446744073709551616)
  logLoLower := (9252743719 / 1000000000)
  logHiLower := (2353931663 / 250000000)
  heightExponent := 16454
  cuts := [11356, 145, 31, 13, 8, 6, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2]

def robinFiniteRow21Blocks : List RobinPrimeProductBlock := [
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
  robinPrimeBlock024,
  robinPrimeBlock025,
  robinPrimeBlock026,
  robinPrimeBlock027,
  robinPrimeBlock028,
  robinPrimeBlock029,
  robinPrimeBlock030,
  robinPrimeBlock031,
  robinPrimeBlock032]

theorem robinFiniteRow21Blocks_checks :
    forall b, Membership.mem robinFiniteRow21Blocks b -> RobinPrimeProductBlockChecks b := by
  intro b hb
  simp only [robinFiniteRow21Blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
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
  . exact robinPrimeBlock025_checks
  . exact robinPrimeBlock026_checks
  . exact robinPrimeBlock027_checks
  . exact robinPrimeBlock028_checks
  . exact robinPrimeBlock029_checks
  . exact robinPrimeBlock030_checks
  . exact robinPrimeBlock031_checks
  . exact robinPrimeBlock032_checks

theorem robinFiniteRow21_products : RobinFiniteProductChecks robinFiniteRow21 := by
  apply RobinFiniteProductChecks.of_first_layer_blocks
    (c := 11356) (tail := [145, 31, 13, 8, 6, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2]) (bs := robinFiniteRow21Blocks) rfl
  . decide +kernel
  . exact robinFiniteRow21Blocks_checks
  . decide +kernel

theorem robinFiniteRow21_checks : RobinFiniteRowChecks robinFiniteRow21 := by
  apply And.intro
  . decide +kernel
  . apply And.intro
    . exact robinFiniteRow21_products
    . decide +kernel

end Robin1984
