import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat81 : List (ℕ × ℕ) := [
  (2470, 1124), (2517, 1008), (2551, 1992), (2572, 840), (2573, 1836), (2819, 1720),
  (2850, 576), (2955, 1080), (2967, 864)
]

private lemma fermat81_c0 : checkFermat 2470 1124 = true := by
  decide +kernel

private lemma fermat81_c1 : checkFermat 2517 1008 = true := by
  decide +kernel

private lemma fermat81_c2 : checkFermat 2551 1992 = true := by
  decide +kernel

private lemma fermat81_c3 : checkFermat 2572 840 = true := by
  decide +kernel

private lemma fermat81_c4 : checkFermat 2573 1836 = true := by
  decide +kernel

private lemma fermat81_c5 : checkFermat 2819 1720 = true := by
  decide +kernel

private lemma fermat81_c6 : checkFermat 2850 576 = true := by
  decide +kernel

private lemma fermat81_c7 : checkFermat 2955 1080 = true := by
  decide +kernel

private lemma fermat81_c8 : checkFermat 2967 864 = true := by
  decide +kernel

lemma fermat81_not_prime :
    ∀ t ∈ fermat81, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat81_c0 (all_not_prime_cons fermat81_c1 (all_not_prime_cons fermat81_c2 (all_not_prime_cons fermat81_c3 (all_not_prime_cons fermat81_c4 (all_not_prime_cons fermat81_c5 (all_not_prime_cons fermat81_c6 (all_not_prime_cons fermat81_c7 (all_not_prime_cons fermat81_c8 (all_not_prime_nil)))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
