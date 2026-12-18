import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat24 : List (ℕ × ℕ) := [
  (758, 1980), (844, 1656), (845, 3876), (1101, 2240)
]

private lemma fermat24_c0 : checkFermat 758 1980 = true := by
  decide +kernel

private lemma fermat24_c1 : checkFermat 844 1656 = true := by
  decide +kernel

private lemma fermat24_c2 : checkFermat 845 3876 = true := by
  decide +kernel

private lemma fermat24_c3 : checkFermat 1101 2240 = true := by
  decide +kernel

lemma fermat24_not_prime :
    ∀ t ∈ fermat24, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat24_c0 (all_not_prime_cons fermat24_c1 (all_not_prime_cons fermat24_c2 (all_not_prime_cons fermat24_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
