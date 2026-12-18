import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat86 : List (ℕ × ℕ) := [
  (3025, 1696), (3040, 812), (3134, 792), (3253, 1344), (3287, 960), (3306, 464),
  (3351, 912), (3372, 360), (3401, 1320), (3422, 480), (3458, 624), (3460, 630),
  (3483, 696), (3583, 1056)
]

private lemma fermat86_c0 : checkFermat 3025 1696 = true := by
  decide +kernel

private lemma fermat86_c1 : checkFermat 3040 812 = true := by
  decide +kernel

private lemma fermat86_c2 : checkFermat 3134 792 = true := by
  decide +kernel

private lemma fermat86_c3 : checkFermat 3253 1344 = true := by
  decide +kernel

private lemma fermat86_c4 : checkFermat 3287 960 = true := by
  decide +kernel

private lemma fermat86_c5 : checkFermat 3306 464 = true := by
  decide +kernel

private lemma fermat86_c6 : checkFermat 3351 912 = true := by
  decide +kernel

private lemma fermat86_c7 : checkFermat 3372 360 = true := by
  decide +kernel

private lemma fermat86_c8 : checkFermat 3401 1320 = true := by
  decide +kernel

private lemma fermat86_c9 : checkFermat 3422 480 = true := by
  decide +kernel

private lemma fermat86_c10 : checkFermat 3458 624 = true := by
  decide +kernel

private lemma fermat86_c11 : checkFermat 3460 630 = true := by
  decide +kernel

private lemma fermat86_c12 : checkFermat 3483 696 = true := by
  decide +kernel

private lemma fermat86_c13 : checkFermat 3583 1056 = true := by
  decide +kernel

lemma fermat86_not_prime :
    ∀ t ∈ fermat86, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat86_c0 (all_not_prime_cons fermat86_c1 (all_not_prime_cons fermat86_c2 (all_not_prime_cons fermat86_c3 (all_not_prime_cons fermat86_c4 (all_not_prime_cons fermat86_c5 (all_not_prime_cons fermat86_c6 (all_not_prime_cons fermat86_c7 (all_not_prime_cons fermat86_c8 (all_not_prime_cons fermat86_c9 (all_not_prime_cons fermat86_c10 (all_not_prime_cons fermat86_c11 (all_not_prime_cons fermat86_c12 (all_not_prime_cons fermat86_c13 (all_not_prime_nil))))))))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
