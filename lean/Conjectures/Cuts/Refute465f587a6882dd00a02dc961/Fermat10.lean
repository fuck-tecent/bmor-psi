import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat10 : List (ℕ × ℕ) := [
  (63, 3104), (191, 4312), (202, 1792), (246, 1488), (303, 2940)
]

private lemma fermat10_c0 : checkFermat 63 3104 = true := by
  decide +kernel

private lemma fermat10_c1 : checkFermat 191 4312 = true := by
  decide +kernel

private lemma fermat10_c2 : checkFermat 202 1792 = true := by
  decide +kernel

private lemma fermat10_c3 : checkFermat 246 1488 = true := by
  decide +kernel

private lemma fermat10_c4 : checkFermat 303 2940 = true := by
  decide +kernel

lemma fermat10_not_prime :
    ∀ t ∈ fermat10, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat10_c0 (all_not_prime_cons fermat10_c1 (all_not_prime_cons fermat10_c2 (all_not_prime_cons fermat10_c3 (all_not_prime_cons fermat10_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
