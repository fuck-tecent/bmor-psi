import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat29 : List (ℕ × ℕ) := [
  (819, 2600), (1034, 1840), (1054, 1560), (1105, 3616)
]

private lemma fermat29_c0 : checkFermat 819 2600 = true := by
  decide +kernel

private lemma fermat29_c1 : checkFermat 1034 1840 = true := by
  decide +kernel

private lemma fermat29_c2 : checkFermat 1054 1560 = true := by
  decide +kernel

private lemma fermat29_c3 : checkFermat 1105 3616 = true := by
  decide +kernel

lemma fermat29_not_prime :
    ∀ t ∈ fermat29, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat29_c0 (all_not_prime_cons fermat29_c1 (all_not_prime_cons fermat29_c2 (all_not_prime_cons fermat29_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
