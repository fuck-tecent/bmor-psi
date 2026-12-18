import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat50 : List (ℕ × ℕ) := [
  (1483, 3120), (1551, 1800), (1584, 1044), (1774, 1320), (1777, 2160)
]

private lemma fermat50_c0 : checkFermat 1483 3120 = true := by
  decide +kernel

private lemma fermat50_c1 : checkFermat 1551 1800 = true := by
  decide +kernel

private lemma fermat50_c2 : checkFermat 1584 1044 = true := by
  decide +kernel

private lemma fermat50_c3 : checkFermat 1774 1320 = true := by
  decide +kernel

private lemma fermat50_c4 : checkFermat 1777 2160 = true := by
  decide +kernel

lemma fermat50_not_prime :
    ∀ t ∈ fermat50, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat50_c0 (all_not_prime_cons fermat50_c1 (all_not_prime_cons fermat50_c2 (all_not_prime_cons fermat50_c3 (all_not_prime_cons fermat50_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
