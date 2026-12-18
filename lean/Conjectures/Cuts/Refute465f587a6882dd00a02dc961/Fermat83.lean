import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat83 : List (ℕ × ℕ) := [
  (2423, 1980), (2475, 1272), (2588, 960), (2697, 1080), (2717, 1600), (2796, 636),
  (2843, 1878), (2888, 780), (2907, 880)
]

private lemma fermat83_c0 : checkFermat 2423 1980 = true := by
  decide +kernel

private lemma fermat83_c1 : checkFermat 2475 1272 = true := by
  decide +kernel

private lemma fermat83_c2 : checkFermat 2588 960 = true := by
  decide +kernel

private lemma fermat83_c3 : checkFermat 2697 1080 = true := by
  decide +kernel

private lemma fermat83_c4 : checkFermat 2717 1600 = true := by
  decide +kernel

private lemma fermat83_c5 : checkFermat 2796 636 = true := by
  decide +kernel

private lemma fermat83_c6 : checkFermat 2843 1878 = true := by
  decide +kernel

private lemma fermat83_c7 : checkFermat 2888 780 = true := by
  decide +kernel

private lemma fermat83_c8 : checkFermat 2907 880 = true := by
  decide +kernel

lemma fermat83_not_prime :
    ∀ t ∈ fermat83, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat83_c0 (all_not_prime_cons fermat83_c1 (all_not_prime_cons fermat83_c2 (all_not_prime_cons fermat83_c3 (all_not_prime_cons fermat83_c4 (all_not_prime_cons fermat83_c5 (all_not_prime_cons fermat83_c6 (all_not_prime_cons fermat83_c7 (all_not_prime_cons fermat83_c8 (all_not_prime_nil)))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
