import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat44 : List (ℕ × ℕ) := [
  (1253, 3468), (1578, 1040), (1610, 1552), (1665, 2036), (1677, 1344)
]

private lemma fermat44_c0 : checkFermat 1253 3468 = true := by
  decide +kernel

private lemma fermat44_c1 : checkFermat 1578 1040 = true := by
  decide +kernel

private lemma fermat44_c2 : checkFermat 1610 1552 = true := by
  decide +kernel

private lemma fermat44_c3 : checkFermat 1665 2036 = true := by
  decide +kernel

private lemma fermat44_c4 : checkFermat 1677 1344 = true := by
  decide +kernel

lemma fermat44_not_prime :
    ∀ t ∈ fermat44, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat44_c0 (all_not_prime_cons fermat44_c1 (all_not_prime_cons fermat44_c2 (all_not_prime_cons fermat44_c3 (all_not_prime_cons fermat44_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
