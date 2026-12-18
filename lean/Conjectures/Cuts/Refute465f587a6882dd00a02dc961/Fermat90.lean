import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat90 : List (ℕ × ℕ) := [
  (3155, 1566), (3207, 800), (3228, 492), (3239, 1482), (3246, 480), (3255, 972),
  (3304, 708), (3309, 936), (3331, 1272), (3337, 1104), (3454, 632), (3494, 612),
  (3522, 320), (3561, 756)
]

private lemma fermat90_c0 : checkFermat 3155 1566 = true := by
  decide +kernel

private lemma fermat90_c1 : checkFermat 3207 800 = true := by
  decide +kernel

private lemma fermat90_c2 : checkFermat 3228 492 = true := by
  decide +kernel

private lemma fermat90_c3 : checkFermat 3239 1482 = true := by
  decide +kernel

private lemma fermat90_c4 : checkFermat 3246 480 = true := by
  decide +kernel

private lemma fermat90_c5 : checkFermat 3255 972 = true := by
  decide +kernel

private lemma fermat90_c6 : checkFermat 3304 708 = true := by
  decide +kernel

private lemma fermat90_c7 : checkFermat 3309 936 = true := by
  decide +kernel

private lemma fermat90_c8 : checkFermat 3331 1272 = true := by
  decide +kernel

private lemma fermat90_c9 : checkFermat 3337 1104 = true := by
  decide +kernel

private lemma fermat90_c10 : checkFermat 3454 632 = true := by
  decide +kernel

private lemma fermat90_c11 : checkFermat 3494 612 = true := by
  decide +kernel

private lemma fermat90_c12 : checkFermat 3522 320 = true := by
  decide +kernel

private lemma fermat90_c13 : checkFermat 3561 756 = true := by
  decide +kernel

lemma fermat90_not_prime :
    ∀ t ∈ fermat90, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat90_c0 (all_not_prime_cons fermat90_c1 (all_not_prime_cons fermat90_c2 (all_not_prime_cons fermat90_c3 (all_not_prime_cons fermat90_c4 (all_not_prime_cons fermat90_c5 (all_not_prime_cons fermat90_c6 (all_not_prime_cons fermat90_c7 (all_not_prime_cons fermat90_c8 (all_not_prime_cons fermat90_c9 (all_not_prime_cons fermat90_c10 (all_not_prime_cons fermat90_c11 (all_not_prime_cons fermat90_c12 (all_not_prime_cons fermat90_c13 (all_not_prime_nil))))))))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
