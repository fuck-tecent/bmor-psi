import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat82 : List (ℕ × ℕ) := [
  (2450, 1120), (2512, 768), (2645, 1980), (2713, 1680), (2733, 1152), (2765, 1836),
  (2778, 648), (2824, 864), (2940, 540), (2979, 984)
]

private lemma fermat82_c0 : checkFermat 2450 1120 = true := by
  decide +kernel

private lemma fermat82_c1 : checkFermat 2512 768 = true := by
  decide +kernel

private lemma fermat82_c2 : checkFermat 2645 1980 = true := by
  decide +kernel

private lemma fermat82_c3 : checkFermat 2713 1680 = true := by
  decide +kernel

private lemma fermat82_c4 : checkFermat 2733 1152 = true := by
  decide +kernel

private lemma fermat82_c5 : checkFermat 2765 1836 = true := by
  decide +kernel

private lemma fermat82_c6 : checkFermat 2778 648 = true := by
  decide +kernel

private lemma fermat82_c7 : checkFermat 2824 864 = true := by
  decide +kernel

private lemma fermat82_c8 : checkFermat 2940 540 = true := by
  decide +kernel

private lemma fermat82_c9 : checkFermat 2979 984 = true := by
  decide +kernel

lemma fermat82_not_prime :
    ∀ t ∈ fermat82, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat82_c0 (all_not_prime_cons fermat82_c1 (all_not_prime_cons fermat82_c2 (all_not_prime_cons fermat82_c3 (all_not_prime_cons fermat82_c4 (all_not_prime_cons fermat82_c5 (all_not_prime_cons fermat82_c6 (all_not_prime_cons fermat82_c7 (all_not_prime_cons fermat82_c8 (all_not_prime_cons fermat82_c9 (all_not_prime_nil))))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
