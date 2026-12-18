import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat34 : List (ℕ × ℕ) := [
  (923, 3640), (1017, 1728), (1033, 2880), (1164, 1184)
]

private lemma fermat34_c0 : checkFermat 923 3640 = true := by
  decide +kernel

private lemma fermat34_c1 : checkFermat 1017 1728 = true := by
  decide +kernel

private lemma fermat34_c2 : checkFermat 1033 2880 = true := by
  decide +kernel

private lemma fermat34_c3 : checkFermat 1164 1184 = true := by
  decide +kernel

lemma fermat34_not_prime :
    ∀ t ∈ fermat34, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat34_c0 (all_not_prime_cons fermat34_c1 (all_not_prime_cons fermat34_c2 (all_not_prime_cons fermat34_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
