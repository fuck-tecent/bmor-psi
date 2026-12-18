import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat42 : List (ℕ × ℕ) := [
  (893, 3276), (1030, 1680), (1081, 3300)
]

private lemma fermat42_c0 : checkFermat 893 3276 = true := by
  decide +kernel

private lemma fermat42_c1 : checkFermat 1030 1680 = true := by
  decide +kernel

private lemma fermat42_c2 : checkFermat 1081 3300 = true := by
  decide +kernel

lemma fermat42_not_prime :
    ∀ t ∈ fermat42, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat42_c0 (all_not_prime_cons fermat42_c1 (all_not_prime_cons fermat42_c2 (all_not_prime_nil)))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
