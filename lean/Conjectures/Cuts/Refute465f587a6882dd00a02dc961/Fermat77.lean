import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat77 : List (ℕ × ℕ) := [
  (2426, 960), (2460, 672), (2468, 924), (2484, 744), (2515, 2206), (2553, 1440),
  (2703, 1344), (2704, 1008), (2969, 1752)
]

private lemma fermat77_c0 : checkFermat 2426 960 = true := by
  decide +kernel

private lemma fermat77_c1 : checkFermat 2460 672 = true := by
  decide +kernel

private lemma fermat77_c2 : checkFermat 2468 924 = true := by
  decide +kernel

private lemma fermat77_c3 : checkFermat 2484 744 = true := by
  decide +kernel

private lemma fermat77_c4 : checkFermat 2515 2206 = true := by
  decide +kernel

private lemma fermat77_c5 : checkFermat 2553 1440 = true := by
  decide +kernel

private lemma fermat77_c6 : checkFermat 2703 1344 = true := by
  decide +kernel

private lemma fermat77_c7 : checkFermat 2704 1008 = true := by
  decide +kernel

private lemma fermat77_c8 : checkFermat 2969 1752 = true := by
  decide +kernel

lemma fermat77_not_prime :
    ∀ t ∈ fermat77, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat77_c0 (all_not_prime_cons fermat77_c1 (all_not_prime_cons fermat77_c2 (all_not_prime_cons fermat77_c3 (all_not_prime_cons fermat77_c4 (all_not_prime_cons fermat77_c5 (all_not_prime_cons fermat77_c6 (all_not_prime_cons fermat77_c7 (all_not_prime_cons fermat77_c8 (all_not_prime_nil)))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
