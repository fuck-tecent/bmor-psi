import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat46 : List (ℕ × ℕ) := [
  (1282, 1344), (1309, 3412), (1364, 1584), (1440, 1092), (1545, 2112)
]

private lemma fermat46_c0 : checkFermat 1282 1344 = true := by
  decide +kernel

private lemma fermat46_c1 : checkFermat 1309 3412 = true := by
  decide +kernel

private lemma fermat46_c2 : checkFermat 1364 1584 = true := by
  decide +kernel

private lemma fermat46_c3 : checkFermat 1440 1092 = true := by
  decide +kernel

private lemma fermat46_c4 : checkFermat 1545 2112 = true := by
  decide +kernel

lemma fermat46_not_prime :
    ∀ t ∈ fermat46, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat46_c0 (all_not_prime_cons fermat46_c1 (all_not_prime_cons fermat46_c2 (all_not_prime_cons fermat46_c3 (all_not_prime_cons fermat46_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
