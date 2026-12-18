import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat06 : List (ℕ × ℕ) := [
  (13, 4416), (174, 1512), (231, 2988), (455, 4000), (576, 1380)
]

private lemma fermat06_c0 : checkFermat 13 4416 = true := by
  decide +kernel

private lemma fermat06_c1 : checkFermat 174 1512 = true := by
  decide +kernel

private lemma fermat06_c2 : checkFermat 231 2988 = true := by
  decide +kernel

private lemma fermat06_c3 : checkFermat 455 4000 = true := by
  decide +kernel

private lemma fermat06_c4 : checkFermat 576 1380 = true := by
  decide +kernel

lemma fermat06_not_prime :
    ∀ t ∈ fermat06, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat06_c0 (all_not_prime_cons fermat06_c1 (all_not_prime_cons fermat06_c2 (all_not_prime_cons fermat06_c3 (all_not_prime_cons fermat06_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
