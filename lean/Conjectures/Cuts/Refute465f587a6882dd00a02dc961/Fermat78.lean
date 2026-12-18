import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat78 : List (ℕ × ℕ) := [
  (2400, 756), (2432, 912), (2481, 1476), (2561, 2160), (2660, 1030), (2692, 672),
  (2715, 1332), (2801, 1792), (2870, 924)
]

private lemma fermat78_c0 : checkFermat 2400 756 = true := by
  decide +kernel

private lemma fermat78_c1 : checkFermat 2432 912 = true := by
  decide +kernel

private lemma fermat78_c2 : checkFermat 2481 1476 = true := by
  decide +kernel

private lemma fermat78_c3 : checkFermat 2561 2160 = true := by
  decide +kernel

private lemma fermat78_c4 : checkFermat 2660 1030 = true := by
  decide +kernel

private lemma fermat78_c5 : checkFermat 2692 672 = true := by
  decide +kernel

private lemma fermat78_c6 : checkFermat 2715 1332 = true := by
  decide +kernel

private lemma fermat78_c7 : checkFermat 2801 1792 = true := by
  decide +kernel

private lemma fermat78_c8 : checkFermat 2870 924 = true := by
  decide +kernel

lemma fermat78_not_prime :
    ∀ t ∈ fermat78, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat78_c0 (all_not_prime_cons fermat78_c1 (all_not_prime_cons fermat78_c2 (all_not_prime_cons fermat78_c3 (all_not_prime_cons fermat78_c4 (all_not_prime_cons fermat78_c5 (all_not_prime_cons fermat78_c6 (all_not_prime_cons fermat78_c7 (all_not_prime_cons fermat78_c8 (all_not_prime_nil)))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
