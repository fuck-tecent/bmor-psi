import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat45 : List (ℕ × ℕ) := [
  (1265, 3456), (1436, 1560), (1516, 1368), (1623, 2064), (1704, 1004)
]

private lemma fermat45_c0 : checkFermat 1265 3456 = true := by
  decide +kernel

private lemma fermat45_c1 : checkFermat 1436 1560 = true := by
  decide +kernel

private lemma fermat45_c2 : checkFermat 1516 1368 = true := by
  decide +kernel

private lemma fermat45_c3 : checkFermat 1623 2064 = true := by
  decide +kernel

private lemma fermat45_c4 : checkFermat 1704 1004 = true := by
  decide +kernel

lemma fermat45_not_prime :
    ∀ t ∈ fermat45, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat45_c0 (all_not_prime_cons fermat45_c1 (all_not_prime_cons fermat45_c2 (all_not_prime_cons fermat45_c3 (all_not_prime_cons fermat45_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
