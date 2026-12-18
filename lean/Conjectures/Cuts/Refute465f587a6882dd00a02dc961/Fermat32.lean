import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat32 : List (ℕ × ℕ) := [
  (808, 1836), (827, 2880), (853, 3744), (1134, 1056)
]

private lemma fermat32_c0 : checkFermat 808 1836 = true := by
  decide +kernel

private lemma fermat32_c1 : checkFermat 827 2880 = true := by
  decide +kernel

private lemma fermat32_c2 : checkFermat 853 3744 = true := by
  decide +kernel

private lemma fermat32_c3 : checkFermat 1134 1056 = true := by
  decide +kernel

lemma fermat32_not_prime :
    ∀ t ∈ fermat32, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat32_c0 (all_not_prime_cons fermat32_c1 (all_not_prime_cons fermat32_c2 (all_not_prime_cons fermat32_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
