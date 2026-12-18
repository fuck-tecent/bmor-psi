import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat68 : List (ℕ × ℕ) := [
  (1912, 1120), (1917, 1280), (2081, 2484), (2083, 2016), (2240, 1152), (2346, 720),
  (2377, 1584)
]

private lemma fermat68_c0 : checkFermat 1912 1120 = true := by
  decide +kernel

private lemma fermat68_c1 : checkFermat 1917 1280 = true := by
  decide +kernel

private lemma fermat68_c2 : checkFermat 2081 2484 = true := by
  decide +kernel

private lemma fermat68_c3 : checkFermat 2083 2016 = true := by
  decide +kernel

private lemma fermat68_c4 : checkFermat 2240 1152 = true := by
  decide +kernel

private lemma fermat68_c5 : checkFermat 2346 720 = true := by
  decide +kernel

private lemma fermat68_c6 : checkFermat 2377 1584 = true := by
  decide +kernel

lemma fermat68_not_prime :
    ∀ t ∈ fermat68, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat68_c0 (all_not_prime_cons fermat68_c1 (all_not_prime_cons fermat68_c2 (all_not_prime_cons fermat68_c3 (all_not_prime_cons fermat68_c4 (all_not_prime_cons fermat68_c5 (all_not_prime_cons fermat68_c6 (all_not_prime_nil)))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
