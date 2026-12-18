import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat84 : List (ℕ × ℕ) := [
  (2419, 1932), (2440, 972), (2442, 576), (2636, 888), (2651, 1944), (2676, 600),
  (2732, 792), (2807, 1528), (2837, 1344), (2973, 1040)
]

private lemma fermat84_c0 : checkFermat 2419 1932 = true := by
  decide +kernel

private lemma fermat84_c1 : checkFermat 2440 972 = true := by
  decide +kernel

private lemma fermat84_c2 : checkFermat 2442 576 = true := by
  decide +kernel

private lemma fermat84_c3 : checkFermat 2636 888 = true := by
  decide +kernel

private lemma fermat84_c4 : checkFermat 2651 1944 = true := by
  decide +kernel

private lemma fermat84_c5 : checkFermat 2676 600 = true := by
  decide +kernel

private lemma fermat84_c6 : checkFermat 2732 792 = true := by
  decide +kernel

private lemma fermat84_c7 : checkFermat 2807 1528 = true := by
  decide +kernel

private lemma fermat84_c8 : checkFermat 2837 1344 = true := by
  decide +kernel

private lemma fermat84_c9 : checkFermat 2973 1040 = true := by
  decide +kernel

lemma fermat84_not_prime :
    ∀ t ∈ fermat84, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat84_c0 (all_not_prime_cons fermat84_c1 (all_not_prime_cons fermat84_c2 (all_not_prime_cons fermat84_c3 (all_not_prime_cons fermat84_c4 (all_not_prime_cons fermat84_c5 (all_not_prime_cons fermat84_c6 (all_not_prime_cons fermat84_c7 (all_not_prime_cons fermat84_c8 (all_not_prime_cons fermat84_c9 (all_not_prime_nil))))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
