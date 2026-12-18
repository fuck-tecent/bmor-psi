import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat30 : List (ℕ × ℕ) := [
  (661, 3900), (813, 2604), (824, 1948), (1172, 1400)
]

private lemma fermat30_c0 : checkFermat 661 3900 = true := by
  decide +kernel

private lemma fermat30_c1 : checkFermat 813 2604 = true := by
  decide +kernel

private lemma fermat30_c2 : checkFermat 824 1948 = true := by
  decide +kernel

private lemma fermat30_c3 : checkFermat 1172 1400 = true := by
  decide +kernel

lemma fermat30_not_prime :
    ∀ t ∈ fermat30, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat30_c0 (all_not_prime_cons fermat30_c1 (all_not_prime_cons fermat30_c2 (all_not_prime_cons fermat30_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
