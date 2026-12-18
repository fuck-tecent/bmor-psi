import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat19 : List (ℕ × ℕ) := [
  (8, 2356), (151, 3912), (368, 1860), (467, 3168), (518, 2100)
]

private lemma fermat19_c0 : checkFermat 8 2356 = true := by
  decide +kernel

private lemma fermat19_c1 : checkFermat 151 3912 = true := by
  decide +kernel

private lemma fermat19_c2 : checkFermat 368 1860 = true := by
  decide +kernel

private lemma fermat19_c3 : checkFermat 467 3168 = true := by
  decide +kernel

private lemma fermat19_c4 : checkFermat 518 2100 = true := by
  decide +kernel

lemma fermat19_not_prime :
    ∀ t ∈ fermat19, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat19_c0 (all_not_prime_cons fermat19_c1 (all_not_prime_cons fermat19_c2 (all_not_prime_cons fermat19_c3 (all_not_prime_cons fermat19_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
