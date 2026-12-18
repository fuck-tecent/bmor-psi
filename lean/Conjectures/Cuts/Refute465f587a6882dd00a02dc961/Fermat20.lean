import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat20 : List (ℕ × ℕ) := [
  (643, 4078), (644, 2038), (879, 2160), (1070, 1640)
]

private lemma fermat20_c0 : checkFermat 643 4078 = true := by
  decide +kernel

private lemma fermat20_c1 : checkFermat 644 2038 = true := by
  decide +kernel

private lemma fermat20_c2 : checkFermat 879 2160 = true := by
  decide +kernel

private lemma fermat20_c3 : checkFermat 1070 1640 = true := by
  decide +kernel

lemma fermat20_not_prime :
    ∀ t ∈ fermat20, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat20_c0 (all_not_prime_cons fermat20_c1 (all_not_prime_cons fermat20_c2 (all_not_prime_cons fermat20_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
