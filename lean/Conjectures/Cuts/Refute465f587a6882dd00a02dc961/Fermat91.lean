import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat91 : List (ℕ × ℕ) := [
  (3089, 1540), (3110, 720), (3141, 960), (3150, 520), (3163, 1558), (3195, 1016),
  (3218, 736), (3262, 576), (3317, 1120), (3465, 836), (3498, 384), (3515, 1120),
  (3591, 672), (3592, 448)
]

private lemma fermat91_c0 : checkFermat 3089 1540 = true := by
  decide +kernel

private lemma fermat91_c1 : checkFermat 3110 720 = true := by
  decide +kernel

private lemma fermat91_c2 : checkFermat 3141 960 = true := by
  decide +kernel

private lemma fermat91_c3 : checkFermat 3150 520 = true := by
  decide +kernel

private lemma fermat91_c4 : checkFermat 3163 1558 = true := by
  decide +kernel

private lemma fermat91_c5 : checkFermat 3195 1016 = true := by
  decide +kernel

private lemma fermat91_c6 : checkFermat 3218 736 = true := by
  decide +kernel

private lemma fermat91_c7 : checkFermat 3262 576 = true := by
  decide +kernel

private lemma fermat91_c8 : checkFermat 3317 1120 = true := by
  decide +kernel

private lemma fermat91_c9 : checkFermat 3465 836 = true := by
  decide +kernel

private lemma fermat91_c10 : checkFermat 3498 384 = true := by
  decide +kernel

private lemma fermat91_c11 : checkFermat 3515 1120 = true := by
  decide +kernel

private lemma fermat91_c12 : checkFermat 3591 672 = true := by
  decide +kernel

private lemma fermat91_c13 : checkFermat 3592 448 = true := by
  decide +kernel

lemma fermat91_not_prime :
    ∀ t ∈ fermat91, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat91_c0 (all_not_prime_cons fermat91_c1 (all_not_prime_cons fermat91_c2 (all_not_prime_cons fermat91_c3 (all_not_prime_cons fermat91_c4 (all_not_prime_cons fermat91_c5 (all_not_prime_cons fermat91_c6 (all_not_prime_cons fermat91_c7 (all_not_prime_cons fermat91_c8 (all_not_prime_cons fermat91_c9 (all_not_prime_cons fermat91_c10 (all_not_prime_cons fermat91_c11 (all_not_prime_cons fermat91_c12 (all_not_prime_cons fermat91_c13 (all_not_prime_nil))))))))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
