import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat12 : List (ℕ × ℕ) := [
  (72, 1200), (119, 4602), (309, 2940), (508, 1764), (548, 2086)
]

private lemma fermat12_c0 : checkFermat 72 1200 = true := by
  decide +kernel

private lemma fermat12_c1 : checkFermat 119 4602 = true := by
  decide +kernel

private lemma fermat12_c2 : checkFermat 309 2940 = true := by
  decide +kernel

private lemma fermat12_c3 : checkFermat 508 1764 = true := by
  decide +kernel

private lemma fermat12_c4 : checkFermat 548 2086 = true := by
  decide +kernel

lemma fermat12_not_prime :
    ∀ t ∈ fermat12, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat12_c0 (all_not_prime_cons fermat12_c1 (all_not_prime_cons fermat12_c2 (all_not_prime_cons fermat12_c3 (all_not_prime_cons fermat12_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
