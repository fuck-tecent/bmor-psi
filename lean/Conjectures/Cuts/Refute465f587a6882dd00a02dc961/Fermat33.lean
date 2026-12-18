import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat33 : List (ℕ × ℕ) := [
  (749, 3808), (810, 1296), (1097, 2800), (1126, 1680)
]

private lemma fermat33_c0 : checkFermat 749 3808 = true := by
  decide +kernel

private lemma fermat33_c1 : checkFermat 810 1296 = true := by
  decide +kernel

private lemma fermat33_c2 : checkFermat 1097 2800 = true := by
  decide +kernel

private lemma fermat33_c3 : checkFermat 1126 1680 = true := by
  decide +kernel

lemma fermat33_not_prime :
    ∀ t ∈ fermat33, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat33_c0 (all_not_prime_cons fermat33_c1 (all_not_prime_cons fermat33_c2 (all_not_prime_cons fermat33_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
