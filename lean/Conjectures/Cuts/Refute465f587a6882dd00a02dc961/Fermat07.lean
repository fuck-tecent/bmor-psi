import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat07 : List (ℕ × ℕ) := [
  (82, 1792), (253, 4320), (302, 1536), (428, 2016), (513, 2640)
]

private lemma fermat07_c0 : checkFermat 82 1792 = true := by
  decide +kernel

private lemma fermat07_c1 : checkFermat 253 4320 = true := by
  decide +kernel

private lemma fermat07_c2 : checkFermat 302 1536 = true := by
  decide +kernel

private lemma fermat07_c3 : checkFermat 428 2016 = true := by
  decide +kernel

private lemma fermat07_c4 : checkFermat 513 2640 = true := by
  decide +kernel

lemma fermat07_not_prime :
    ∀ t ∈ fermat07, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat07_c0 (all_not_prime_cons fermat07_c1 (all_not_prime_cons fermat07_c2 (all_not_prime_cons fermat07_c3 (all_not_prime_cons fermat07_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
