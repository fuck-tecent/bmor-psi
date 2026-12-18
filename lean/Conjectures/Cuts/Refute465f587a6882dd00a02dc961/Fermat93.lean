import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat93 : List (ℕ × ℕ) := [
  (3602, 384), (3630, 288), (3637, 720), (3661, 1060), (3684, 344), (3694, 512),
  (3695, 936), (3721, 720), (3737, 784), (3739, 982), (3777, 432), (3798, 240),
  (3805, 780), (3807, 480), (3847, 600), (3886, 360), (3918, 264), (3930, 240),
  (3934, 392), (3990, 240), (4001, 612), (4011, 468), (4056, 216), (4070, 324),
  (4077, 336), (4103, 618), (4125, 396), (4158, 184), (4162, 192), (4172, 200)
]

private lemma fermat93_c0 : checkFermat 3602 384 = true := by
  decide +kernel

private lemma fermat93_c1 : checkFermat 3630 288 = true := by
  decide +kernel

private lemma fermat93_c2 : checkFermat 3637 720 = true := by
  decide +kernel

private lemma fermat93_c3 : checkFermat 3661 1060 = true := by
  decide +kernel

private lemma fermat93_c4 : checkFermat 3684 344 = true := by
  decide +kernel

private lemma fermat93_c5 : checkFermat 3694 512 = true := by
  decide +kernel

private lemma fermat93_c6 : checkFermat 3695 936 = true := by
  decide +kernel

private lemma fermat93_c7 : checkFermat 3721 720 = true := by
  decide +kernel

private lemma fermat93_c8 : checkFermat 3737 784 = true := by
  decide +kernel

private lemma fermat93_c9 : checkFermat 3739 982 = true := by
  decide +kernel

private lemma fermat93_c10 : checkFermat 3777 432 = true := by
  decide +kernel

private lemma fermat93_c11 : checkFermat 3798 240 = true := by
  decide +kernel

private lemma fermat93_c12 : checkFermat 3805 780 = true := by
  decide +kernel

private lemma fermat93_c13 : checkFermat 3807 480 = true := by
  decide +kernel

private lemma fermat93_c14 : checkFermat 3847 600 = true := by
  decide +kernel

private lemma fermat93_c15 : checkFermat 3886 360 = true := by
  decide +kernel

private lemma fermat93_c16 : checkFermat 3918 264 = true := by
  decide +kernel

private lemma fermat93_c17 : checkFermat 3930 240 = true := by
  decide +kernel

private lemma fermat93_c18 : checkFermat 3934 392 = true := by
  decide +kernel

private lemma fermat93_c19 : checkFermat 3990 240 = true := by
  decide +kernel

private lemma fermat93_c20 : checkFermat 4001 612 = true := by
  decide +kernel

private lemma fermat93_c21 : checkFermat 4011 468 = true := by
  decide +kernel

private lemma fermat93_c22 : checkFermat 4056 216 = true := by
  decide +kernel

private lemma fermat93_c23 : checkFermat 4070 324 = true := by
  decide +kernel

private lemma fermat93_c24 : checkFermat 4077 336 = true := by
  decide +kernel

private lemma fermat93_c25 : checkFermat 4103 618 = true := by
  decide +kernel

private lemma fermat93_c26 : checkFermat 4125 396 = true := by
  decide +kernel

private lemma fermat93_c27 : checkFermat 4158 184 = true := by
  decide +kernel

private lemma fermat93_c28 : checkFermat 4162 192 = true := by
  decide +kernel

private lemma fermat93_c29 : checkFermat 4172 200 = true := by
  decide +kernel

lemma fermat93_not_prime :
    ∀ t ∈ fermat93, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat93_c0 (all_not_prime_cons fermat93_c1 (all_not_prime_cons fermat93_c2 (all_not_prime_cons fermat93_c3 (all_not_prime_cons fermat93_c4 (all_not_prime_cons fermat93_c5 (all_not_prime_cons fermat93_c6 (all_not_prime_cons fermat93_c7 (all_not_prime_cons fermat93_c8 (all_not_prime_cons fermat93_c9 (all_not_prime_cons fermat93_c10 (all_not_prime_cons fermat93_c11 (all_not_prime_cons fermat93_c12 (all_not_prime_cons fermat93_c13 (all_not_prime_cons fermat93_c14 (all_not_prime_cons fermat93_c15 (all_not_prime_cons fermat93_c16 (all_not_prime_cons fermat93_c17 (all_not_prime_cons fermat93_c18 (all_not_prime_cons fermat93_c19 (all_not_prime_cons fermat93_c20 (all_not_prime_cons fermat93_c21 (all_not_prime_cons fermat93_c22 (all_not_prime_cons fermat93_c23 (all_not_prime_cons fermat93_c24 (all_not_prime_cons fermat93_c25 (all_not_prime_cons fermat93_c26 (all_not_prime_cons fermat93_c27 (all_not_prime_cons fermat93_c28 (all_not_prime_cons fermat93_c29 (all_not_prime_nil))))))))))))))))))))))))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
