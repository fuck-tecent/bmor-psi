import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat59 : List (ℕ × ℕ) := [
  (1457, 2608), (1466, 1440), (1647, 1600), (1746, 960), (1799, 2808)
]

private lemma fermat59_c0 : checkFermat 1457 2608 = true := by
  decide +kernel

private lemma fermat59_c1 : checkFermat 1466 1440 = true := by
  decide +kernel

private lemma fermat59_c2 : checkFermat 1647 1600 = true := by
  decide +kernel

private lemma fermat59_c3 : checkFermat 1746 960 = true := by
  decide +kernel

private lemma fermat59_c4 : checkFermat 1799 2808 = true := by
  decide +kernel

lemma fermat59_not_prime :
    ∀ t ∈ fermat59, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat59_c0 (all_not_prime_cons fermat59_c1 (all_not_prime_cons fermat59_c2 (all_not_prime_cons fermat59_c3 (all_not_prime_cons fermat59_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
