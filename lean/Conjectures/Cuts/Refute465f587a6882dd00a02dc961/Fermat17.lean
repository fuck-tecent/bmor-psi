import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat17 : List (ℕ × ℕ) := [
  (61, 4524), (99, 2904), (424, 1836), (445, 3312)
]

private lemma fermat17_c0 : checkFermat 61 4524 = true := by
  decide +kernel

private lemma fermat17_c1 : checkFermat 99 2904 = true := by
  decide +kernel

private lemma fermat17_c2 : checkFermat 424 1836 = true := by
  decide +kernel

private lemma fermat17_c3 : checkFermat 445 3312 = true := by
  decide +kernel

lemma fermat17_not_prime :
    ∀ t ∈ fermat17, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat17_c0 (all_not_prime_cons fermat17_c1 (all_not_prime_cons fermat17_c2 (all_not_prime_cons fermat17_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
