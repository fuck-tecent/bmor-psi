import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat51 : List (ℕ × ℕ) := [
  (1335, 2256), (1611, 1920), (1673, 3048), (1702, 1200), (1712, 1008)
]

private lemma fermat51_c0 : checkFermat 1335 2256 = true := by
  decide +kernel

private lemma fermat51_c1 : checkFermat 1611 1920 = true := by
  decide +kernel

private lemma fermat51_c2 : checkFermat 1673 3048 = true := by
  decide +kernel

private lemma fermat51_c3 : checkFermat 1702 1200 = true := by
  decide +kernel

private lemma fermat51_c4 : checkFermat 1712 1008 = true := by
  decide +kernel

lemma fermat51_not_prime :
    ∀ t ∈ fermat51, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat51_c0 (all_not_prime_cons fermat51_c1 (all_not_prime_cons fermat51_c2 (all_not_prime_cons fermat51_c3 (all_not_prime_cons fermat51_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
