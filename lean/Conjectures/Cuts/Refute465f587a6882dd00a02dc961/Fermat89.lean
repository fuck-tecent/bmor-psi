import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat89 : List (ℕ × ℕ) := [
  (3018, 560), (3031, 1584), (3069, 1008), (3070, 696), (3093, 1080), (3096, 540),
  (3102, 432), (3116, 720), (3147, 720), (3161, 1332), (3231, 840), (3275, 1446),
  (3381, 888), (3486, 408)
]

private lemma fermat89_c0 : checkFermat 3018 560 = true := by
  decide +kernel

private lemma fermat89_c1 : checkFermat 3031 1584 = true := by
  decide +kernel

private lemma fermat89_c2 : checkFermat 3069 1008 = true := by
  decide +kernel

private lemma fermat89_c3 : checkFermat 3070 696 = true := by
  decide +kernel

private lemma fermat89_c4 : checkFermat 3093 1080 = true := by
  decide +kernel

private lemma fermat89_c5 : checkFermat 3096 540 = true := by
  decide +kernel

private lemma fermat89_c6 : checkFermat 3102 432 = true := by
  decide +kernel

private lemma fermat89_c7 : checkFermat 3116 720 = true := by
  decide +kernel

private lemma fermat89_c8 : checkFermat 3147 720 = true := by
  decide +kernel

private lemma fermat89_c9 : checkFermat 3161 1332 = true := by
  decide +kernel

private lemma fermat89_c10 : checkFermat 3231 840 = true := by
  decide +kernel

private lemma fermat89_c11 : checkFermat 3275 1446 = true := by
  decide +kernel

private lemma fermat89_c12 : checkFermat 3381 888 = true := by
  decide +kernel

private lemma fermat89_c13 : checkFermat 3486 408 = true := by
  decide +kernel

lemma fermat89_not_prime :
    ∀ t ∈ fermat89, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat89_c0 (all_not_prime_cons fermat89_c1 (all_not_prime_cons fermat89_c2 (all_not_prime_cons fermat89_c3 (all_not_prime_cons fermat89_c4 (all_not_prime_cons fermat89_c5 (all_not_prime_cons fermat89_c6 (all_not_prime_cons fermat89_c7 (all_not_prime_cons fermat89_c8 (all_not_prime_cons fermat89_c9 (all_not_prime_cons fermat89_c10 (all_not_prime_cons fermat89_c11 (all_not_prime_cons fermat89_c12 (all_not_prime_cons fermat89_c13 (all_not_prime_nil))))))))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
