import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat22 : List (ℕ × ℕ) := [
  (753, 2268), (764, 1978), (779, 3942), (1114, 1600)
]

private lemma fermat22_c0 : checkFermat 753 2268 = true := by
  decide +kernel

private lemma fermat22_c1 : checkFermat 764 1978 = true := by
  decide +kernel

private lemma fermat22_c2 : checkFermat 779 3942 = true := by
  decide +kernel

private lemma fermat22_c3 : checkFermat 1114 1600 = true := by
  decide +kernel

lemma fermat22_not_prime :
    ∀ t ∈ fermat22, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat22_c0 (all_not_prime_cons fermat22_c1 (all_not_prime_cons fermat22_c2 (all_not_prime_cons fermat22_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
