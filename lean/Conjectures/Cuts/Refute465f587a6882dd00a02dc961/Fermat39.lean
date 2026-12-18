import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat39 : List (ℕ × ℕ) := [
  (679, 3720), (916, 1720), (917, 3040), (924, 1260)
]

private lemma fermat39_c0 : checkFermat 679 3720 = true := by
  decide +kernel

private lemma fermat39_c1 : checkFermat 916 1720 = true := by
  decide +kernel

private lemma fermat39_c2 : checkFermat 917 3040 = true := by
  decide +kernel

private lemma fermat39_c3 : checkFermat 924 1260 = true := by
  decide +kernel

lemma fermat39_not_prime :
    ∀ t ∈ fermat39, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat39_c0 (all_not_prime_cons fermat39_c1 (all_not_prime_cons fermat39_c2 (all_not_prime_cons fermat39_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
