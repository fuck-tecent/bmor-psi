import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat94 : List (ℕ × ℕ) := [
  (3601, 1044), (3606, 360), (3633, 660), (3640, 540), (3665, 900), (3677, 720),
  (3678, 336), (3689, 1032), (3705, 672), (3791, 756), (3799, 840), (3804, 288),
  (3806, 456), (3816, 300), (3864, 240), (3866, 424), (3939, 504), (3945, 432),
  (3958, 380), (3966, 216), (4012, 280), (4029, 360), (4082, 256), (4095, 360),
  (4110, 192), (4115, 606), (4133, 540), (4142, 224), (4190, 216), (4194, 160)
]

private lemma fermat94_c0 : checkFermat 3601 1044 = true := by
  decide +kernel

private lemma fermat94_c1 : checkFermat 3606 360 = true := by
  decide +kernel

private lemma fermat94_c2 : checkFermat 3633 660 = true := by
  decide +kernel

private lemma fermat94_c3 : checkFermat 3640 540 = true := by
  decide +kernel

private lemma fermat94_c4 : checkFermat 3665 900 = true := by
  decide +kernel

private lemma fermat94_c5 : checkFermat 3677 720 = true := by
  decide +kernel

private lemma fermat94_c6 : checkFermat 3678 336 = true := by
  decide +kernel

private lemma fermat94_c7 : checkFermat 3689 1032 = true := by
  decide +kernel

private lemma fermat94_c8 : checkFermat 3705 672 = true := by
  decide +kernel

private lemma fermat94_c9 : checkFermat 3791 756 = true := by
  decide +kernel

private lemma fermat94_c10 : checkFermat 3799 840 = true := by
  decide +kernel

private lemma fermat94_c11 : checkFermat 3804 288 = true := by
  decide +kernel

private lemma fermat94_c12 : checkFermat 3806 456 = true := by
  decide +kernel

private lemma fermat94_c13 : checkFermat 3816 300 = true := by
  decide +kernel

private lemma fermat94_c14 : checkFermat 3864 240 = true := by
  decide +kernel

private lemma fermat94_c15 : checkFermat 3866 424 = true := by
  decide +kernel

private lemma fermat94_c16 : checkFermat 3939 504 = true := by
  decide +kernel

private lemma fermat94_c17 : checkFermat 3945 432 = true := by
  decide +kernel

private lemma fermat94_c18 : checkFermat 3958 380 = true := by
  decide +kernel

private lemma fermat94_c19 : checkFermat 3966 216 = true := by
  decide +kernel

private lemma fermat94_c20 : checkFermat 4012 280 = true := by
  decide +kernel

private lemma fermat94_c21 : checkFermat 4029 360 = true := by
  decide +kernel

private lemma fermat94_c22 : checkFermat 4082 256 = true := by
  decide +kernel

private lemma fermat94_c23 : checkFermat 4095 360 = true := by
  decide +kernel

private lemma fermat94_c24 : checkFermat 4110 192 = true := by
  decide +kernel

private lemma fermat94_c25 : checkFermat 4115 606 = true := by
  decide +kernel

private lemma fermat94_c26 : checkFermat 4133 540 = true := by
  decide +kernel

private lemma fermat94_c27 : checkFermat 4142 224 = true := by
  decide +kernel

private lemma fermat94_c28 : checkFermat 4190 216 = true := by
  decide +kernel

private lemma fermat94_c29 : checkFermat 4194 160 = true := by
  decide +kernel

lemma fermat94_not_prime :
    ∀ t ∈ fermat94, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat94_c0 (all_not_prime_cons fermat94_c1 (all_not_prime_cons fermat94_c2 (all_not_prime_cons fermat94_c3 (all_not_prime_cons fermat94_c4 (all_not_prime_cons fermat94_c5 (all_not_prime_cons fermat94_c6 (all_not_prime_cons fermat94_c7 (all_not_prime_cons fermat94_c8 (all_not_prime_cons fermat94_c9 (all_not_prime_cons fermat94_c10 (all_not_prime_cons fermat94_c11 (all_not_prime_cons fermat94_c12 (all_not_prime_cons fermat94_c13 (all_not_prime_cons fermat94_c14 (all_not_prime_cons fermat94_c15 (all_not_prime_cons fermat94_c16 (all_not_prime_cons fermat94_c17 (all_not_prime_cons fermat94_c18 (all_not_prime_cons fermat94_c19 (all_not_prime_cons fermat94_c20 (all_not_prime_cons fermat94_c21 (all_not_prime_cons fermat94_c22 (all_not_prime_cons fermat94_c23 (all_not_prime_cons fermat94_c24 (all_not_prime_cons fermat94_c25 (all_not_prime_cons fermat94_c26 (all_not_prime_cons fermat94_c27 (all_not_prime_cons fermat94_c28 (all_not_prime_cons fermat94_c29 (all_not_prime_nil))))))))))))))))))))))))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
