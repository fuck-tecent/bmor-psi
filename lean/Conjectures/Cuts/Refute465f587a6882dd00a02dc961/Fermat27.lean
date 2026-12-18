import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat27 : List (ℕ × ℕ) := [
  (704, 1680), (1025, 3696), (1117, 2448), (1148, 1786)
]

private lemma fermat27_c0 : checkFermat 704 1680 = true := by
  decide +kernel

private lemma fermat27_c1 : checkFermat 1025 3696 = true := by
  decide +kernel

private lemma fermat27_c2 : checkFermat 1117 2448 = true := by
  decide +kernel

private lemma fermat27_c3 : checkFermat 1148 1786 = true := by
  decide +kernel

lemma fermat27_not_prime :
    ∀ t ∈ fermat27, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat27_c0 (all_not_prime_cons fermat27_c1 (all_not_prime_cons fermat27_c2 (all_not_prime_cons fermat27_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
