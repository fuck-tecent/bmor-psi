import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat02 : List (ℕ × ℕ) := [
  (25, 3600), (153, 3044), (198, 1344), (415, 4176), (570, 1376)
]

private lemma fermat02_c0 : checkFermat 25 3600 = true := by
  decide +kernel

private lemma fermat02_c1 : checkFermat 153 3044 = true := by
  decide +kernel

private lemma fermat02_c2 : checkFermat 198 1344 = true := by
  decide +kernel

private lemma fermat02_c3 : checkFermat 415 4176 = true := by
  decide +kernel

private lemma fermat02_c4 : checkFermat 570 1376 = true := by
  decide +kernel

lemma fermat02_not_prime :
    ∀ t ∈ fermat02, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat02_c0 (all_not_prime_cons fermat02_c1 (all_not_prime_cons fermat02_c2 (all_not_prime_cons fermat02_c3 (all_not_prime_cons fermat02_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
