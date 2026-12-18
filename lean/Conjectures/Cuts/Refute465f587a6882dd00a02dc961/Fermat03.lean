import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat03 : List (ℕ × ℕ) := [
  (16, 2160), (189, 3020), (281, 4440), (344, 1980), (382, 1440)
]

private lemma fermat03_c0 : checkFermat 16 2160 = true := by
  decide +kernel

private lemma fermat03_c1 : checkFermat 189 3020 = true := by
  decide +kernel

private lemma fermat03_c2 : checkFermat 281 4440 = true := by
  decide +kernel

private lemma fermat03_c3 : checkFermat 344 1980 = true := by
  decide +kernel

private lemma fermat03_c4 : checkFermat 382 1440 = true := by
  decide +kernel

lemma fermat03_not_prime :
    ∀ t ∈ fermat03, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat03_c0 (all_not_prime_cons fermat03_c1 (all_not_prime_cons fermat03_c2 (all_not_prime_cons fermat03_c3 (all_not_prime_cons fermat03_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
