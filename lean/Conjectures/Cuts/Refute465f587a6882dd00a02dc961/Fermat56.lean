import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat56 : List (ℕ × ℕ) := [
  (1213, 3080), (1304, 1708), (1510, 1440), (1565, 2400), (1626, 1008)
]

private lemma fermat56_c0 : checkFermat 1213 3080 = true := by
  decide +kernel

private lemma fermat56_c1 : checkFermat 1304 1708 = true := by
  decide +kernel

private lemma fermat56_c2 : checkFermat 1510 1440 = true := by
  decide +kernel

private lemma fermat56_c3 : checkFermat 1565 2400 = true := by
  decide +kernel

private lemma fermat56_c4 : checkFermat 1626 1008 = true := by
  decide +kernel

lemma fermat56_not_prime :
    ∀ t ∈ fermat56, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat56_c0 (all_not_prime_cons fermat56_c1 (all_not_prime_cons fermat56_c2 (all_not_prime_cons fermat56_c3 (all_not_prime_cons fermat56_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
