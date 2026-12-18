import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat63 : List (ℕ × ℕ) := [
  (1896, 936), (1993, 2728), (2004, 900), (2055, 1512), (2056, 1260), (2078, 1320),
  (2317, 1728)
]

private lemma fermat63_c0 : checkFermat 1896 936 = true := by
  decide +kernel

private lemma fermat63_c1 : checkFermat 1993 2728 = true := by
  decide +kernel

private lemma fermat63_c2 : checkFermat 2004 900 = true := by
  decide +kernel

private lemma fermat63_c3 : checkFermat 2055 1512 = true := by
  decide +kernel

private lemma fermat63_c4 : checkFermat 2056 1260 = true := by
  decide +kernel

private lemma fermat63_c5 : checkFermat 2078 1320 = true := by
  decide +kernel

private lemma fermat63_c6 : checkFermat 2317 1728 = true := by
  decide +kernel

lemma fermat63_not_prime :
    ∀ t ∈ fermat63, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat63_c0 (all_not_prime_cons fermat63_c1 (all_not_prime_cons fermat63_c2 (all_not_prime_cons fermat63_c3 (all_not_prime_cons fermat63_c4 (all_not_prime_cons fermat63_c5 (all_not_prime_cons fermat63_c6 (all_not_prime_nil)))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
