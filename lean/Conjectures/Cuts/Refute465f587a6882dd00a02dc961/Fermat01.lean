import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat01 : List (ℕ × ℕ) := [
  (80, 2100), (129, 3060), (156, 1520), (301, 4420), (586, 1840)
]

private lemma fermat01_c0 : checkFermat 80 2100 = true := by
  decide +kernel

private lemma fermat01_c1 : checkFermat 129 3060 = true := by
  decide +kernel

private lemma fermat01_c2 : checkFermat 156 1520 = true := by
  decide +kernel

private lemma fermat01_c3 : checkFermat 301 4420 = true := by
  decide +kernel

private lemma fermat01_c4 : checkFermat 586 1840 = true := by
  decide +kernel

lemma fermat01_not_prime :
    ∀ t ∈ fermat01, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat01_c0 (all_not_prime_cons fermat01_c1 (all_not_prime_cons fermat01_c2 (all_not_prime_cons fermat01_c3 (all_not_prime_cons fermat01_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
