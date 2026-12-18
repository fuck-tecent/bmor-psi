import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat92 : List (ℕ × ℕ) := [
  (3600, 320), (3603, 744), (3624, 360), (3629, 1092), (3638, 540), (3656, 480),
  (3663, 704), (3700, 432), (3742, 336), (3752, 384), (3757, 768), (3781, 940),
  (3785, 936), (3786, 288), (3822, 240), (3849, 576), (3851, 792), (3908, 360),
  (3963, 440), (3978, 240), (3988, 366), (4022, 240), (4032, 176), (4051, 600),
  (4057, 432), (4068, 216), (4081, 640), (4104, 204), (4146, 192), (4186, 264)
]

private lemma fermat92_c0 : checkFermat 3600 320 = true := by
  decide +kernel

private lemma fermat92_c1 : checkFermat 3603 744 = true := by
  decide +kernel

private lemma fermat92_c2 : checkFermat 3624 360 = true := by
  decide +kernel

private lemma fermat92_c3 : checkFermat 3629 1092 = true := by
  decide +kernel

private lemma fermat92_c4 : checkFermat 3638 540 = true := by
  decide +kernel

private lemma fermat92_c5 : checkFermat 3656 480 = true := by
  decide +kernel

private lemma fermat92_c6 : checkFermat 3663 704 = true := by
  decide +kernel

private lemma fermat92_c7 : checkFermat 3700 432 = true := by
  decide +kernel

private lemma fermat92_c8 : checkFermat 3742 336 = true := by
  decide +kernel

private lemma fermat92_c9 : checkFermat 3752 384 = true := by
  decide +kernel

private lemma fermat92_c10 : checkFermat 3757 768 = true := by
  decide +kernel

private lemma fermat92_c11 : checkFermat 3781 940 = true := by
  decide +kernel

private lemma fermat92_c12 : checkFermat 3785 936 = true := by
  decide +kernel

private lemma fermat92_c13 : checkFermat 3786 288 = true := by
  decide +kernel

private lemma fermat92_c14 : checkFermat 3822 240 = true := by
  decide +kernel

private lemma fermat92_c15 : checkFermat 3849 576 = true := by
  decide +kernel

private lemma fermat92_c16 : checkFermat 3851 792 = true := by
  decide +kernel

private lemma fermat92_c17 : checkFermat 3908 360 = true := by
  decide +kernel

private lemma fermat92_c18 : checkFermat 3963 440 = true := by
  decide +kernel

private lemma fermat92_c19 : checkFermat 3978 240 = true := by
  decide +kernel

private lemma fermat92_c20 : checkFermat 3988 366 = true := by
  decide +kernel

private lemma fermat92_c21 : checkFermat 4022 240 = true := by
  decide +kernel

private lemma fermat92_c22 : checkFermat 4032 176 = true := by
  decide +kernel

private lemma fermat92_c23 : checkFermat 4051 600 = true := by
  decide +kernel

private lemma fermat92_c24 : checkFermat 4057 432 = true := by
  decide +kernel

private lemma fermat92_c25 : checkFermat 4068 216 = true := by
  decide +kernel

private lemma fermat92_c26 : checkFermat 4081 640 = true := by
  decide +kernel

private lemma fermat92_c27 : checkFermat 4104 204 = true := by
  decide +kernel

private lemma fermat92_c28 : checkFermat 4146 192 = true := by
  decide +kernel

private lemma fermat92_c29 : checkFermat 4186 264 = true := by
  decide +kernel

lemma fermat92_not_prime :
    ∀ t ∈ fermat92, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat92_c0 (all_not_prime_cons fermat92_c1 (all_not_prime_cons fermat92_c2 (all_not_prime_cons fermat92_c3 (all_not_prime_cons fermat92_c4 (all_not_prime_cons fermat92_c5 (all_not_prime_cons fermat92_c6 (all_not_prime_cons fermat92_c7 (all_not_prime_cons fermat92_c8 (all_not_prime_cons fermat92_c9 (all_not_prime_cons fermat92_c10 (all_not_prime_cons fermat92_c11 (all_not_prime_cons fermat92_c12 (all_not_prime_cons fermat92_c13 (all_not_prime_cons fermat92_c14 (all_not_prime_cons fermat92_c15 (all_not_prime_cons fermat92_c16 (all_not_prime_cons fermat92_c17 (all_not_prime_cons fermat92_c18 (all_not_prime_cons fermat92_c19 (all_not_prime_cons fermat92_c20 (all_not_prime_cons fermat92_c21 (all_not_prime_cons fermat92_c22 (all_not_prime_cons fermat92_c23 (all_not_prime_cons fermat92_c24 (all_not_prime_cons fermat92_c25 (all_not_prime_cons fermat92_c26 (all_not_prime_cons fermat92_c27 (all_not_prime_cons fermat92_c28 (all_not_prime_cons fermat92_c29 (all_not_prime_nil))))))))))))))))))))))))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
