import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat14 : List (ℕ × ℕ) := [
  (37, 3744), (81, 2304), (121, 4452), (405, 2876), (540, 1280)
]

private lemma fermat14_c0 : checkFermat 37 3744 = true := by
  decide +kernel

private lemma fermat14_c1 : checkFermat 81 2304 = true := by
  decide +kernel

private lemma fermat14_c2 : checkFermat 121 4452 = true := by
  decide +kernel

private lemma fermat14_c3 : checkFermat 405 2876 = true := by
  decide +kernel

private lemma fermat14_c4 : checkFermat 540 1280 = true := by
  decide +kernel

lemma fermat14_not_prime :
    ∀ t ∈ fermat14, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat14_c0 (all_not_prime_cons fermat14_c1 (all_not_prime_cons fermat14_c2 (all_not_prime_cons fermat14_c3 (all_not_prime_cons fermat14_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
