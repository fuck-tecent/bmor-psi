import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat40 : List (ℕ × ℕ) := [
  (628, 1936), (667, 3240), (1038, 1224), (1043, 3384)
]

private lemma fermat40_c0 : checkFermat 628 1936 = true := by
  decide +kernel

private lemma fermat40_c1 : checkFermat 667 3240 = true := by
  decide +kernel

private lemma fermat40_c2 : checkFermat 1038 1224 = true := by
  decide +kernel

private lemma fermat40_c3 : checkFermat 1043 3384 = true := by
  decide +kernel

lemma fermat40_not_prime :
    ∀ t ∈ fermat40, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat40_c0 (all_not_prime_cons fermat40_c1 (all_not_prime_cons fermat40_c2 (all_not_prime_cons fermat40_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
