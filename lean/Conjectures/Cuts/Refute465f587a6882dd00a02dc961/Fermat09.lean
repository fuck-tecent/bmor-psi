import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat09 : List (ℕ × ℕ) := [
  (56, 2332), (279, 2960), (372, 1120), (458, 1920), (509, 3820)
]

private lemma fermat09_c0 : checkFermat 56 2332 = true := by
  decide +kernel

private lemma fermat09_c1 : checkFermat 279 2960 = true := by
  decide +kernel

private lemma fermat09_c2 : checkFermat 372 1120 = true := by
  decide +kernel

private lemma fermat09_c3 : checkFermat 458 1920 = true := by
  decide +kernel

private lemma fermat09_c4 : checkFermat 509 3820 = true := by
  decide +kernel

lemma fermat09_not_prime :
    ∀ t ∈ fermat09, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat09_c0 (all_not_prime_cons fermat09_c1 (all_not_prime_cons fermat09_c2 (all_not_prime_cons fermat09_c3 (all_not_prime_cons fermat09_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
