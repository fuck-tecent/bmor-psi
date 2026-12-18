import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat31 : List (ℕ × ℕ) := [
  (741, 2652), (1060, 1830), (1096, 1512), (1115, 3606)
]

private lemma fermat31_c0 : checkFermat 741 2652 = true := by
  decide +kernel

private lemma fermat31_c1 : checkFermat 1060 1830 = true := by
  decide +kernel

private lemma fermat31_c2 : checkFermat 1096 1512 = true := by
  decide +kernel

private lemma fermat31_c3 : checkFermat 1115 3606 = true := by
  decide +kernel

lemma fermat31_not_prime :
    ∀ t ∈ fermat31, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat31_c0 (all_not_prime_cons fermat31_c1 (all_not_prime_cons fermat31_c2 (all_not_prime_cons fermat31_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
