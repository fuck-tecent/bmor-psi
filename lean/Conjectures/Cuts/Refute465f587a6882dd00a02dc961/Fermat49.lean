import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat49 : List (ℕ × ℕ) := [
  (1215, 1992), (1230, 1152), (1371, 2232), (1422, 800), (1432, 1104), (1643, 3078)
]

private lemma fermat49_c0 : checkFermat 1215 1992 = true := by
  decide +kernel

private lemma fermat49_c1 : checkFermat 1230 1152 = true := by
  decide +kernel

private lemma fermat49_c2 : checkFermat 1371 2232 = true := by
  decide +kernel

private lemma fermat49_c3 : checkFermat 1422 800 = true := by
  decide +kernel

private lemma fermat49_c4 : checkFermat 1432 1104 = true := by
  decide +kernel

private lemma fermat49_c5 : checkFermat 1643 3078 = true := by
  decide +kernel

lemma fermat49_not_prime :
    ∀ t ∈ fermat49, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat49_c0 (all_not_prime_cons fermat49_c1 (all_not_prime_cons fermat49_c2 (all_not_prime_cons fermat49_c3 (all_not_prime_cons fermat49_c4 (all_not_prime_cons fermat49_c5 (all_not_prime_nil))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
