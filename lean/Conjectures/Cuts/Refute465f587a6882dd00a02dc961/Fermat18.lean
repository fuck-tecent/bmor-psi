import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat18 : List (ℕ × ℕ) := [
  (89, 4480), (91, 4200), (126, 1528), (496, 2112), (532, 1672)
]

private lemma fermat18_c0 : checkFermat 89 4480 = true := by
  decide +kernel

private lemma fermat18_c1 : checkFermat 91 4200 = true := by
  decide +kernel

private lemma fermat18_c2 : checkFermat 126 1528 = true := by
  decide +kernel

private lemma fermat18_c3 : checkFermat 496 2112 = true := by
  decide +kernel

private lemma fermat18_c4 : checkFermat 532 1672 = true := by
  decide +kernel

lemma fermat18_not_prime :
    ∀ t ∈ fermat18, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat18_c0 (all_not_prime_cons fermat18_c1 (all_not_prime_cons fermat18_c2 (all_not_prime_cons fermat18_c3 (all_not_prime_cons fermat18_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
