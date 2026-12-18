import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat04 : List (ℕ × ℕ) := [
  (160, 2280), (162, 1152), (379, 4200), (420, 1428), (471, 2592)
]

private lemma fermat04_c0 : checkFermat 160 2280 = true := by
  decide +kernel

private lemma fermat04_c1 : checkFermat 162 1152 = true := by
  decide +kernel

private lemma fermat04_c2 : checkFermat 379 4200 = true := by
  decide +kernel

private lemma fermat04_c3 : checkFermat 420 1428 = true := by
  decide +kernel

private lemma fermat04_c4 : checkFermat 471 2592 = true := by
  decide +kernel

lemma fermat04_not_prime :
    ∀ t ∈ fermat04, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat04_c0 (all_not_prime_cons fermat04_c1 (all_not_prime_cons fermat04_c2 (all_not_prime_cons fermat04_c3 (all_not_prime_cons fermat04_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
