import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat38 : List (ℕ × ℕ) := [
  (997, 2960), (1010, 1792), (1133, 3456)
]

private lemma fermat38_c0 : checkFermat 997 2960 = true := by
  decide +kernel

private lemma fermat38_c1 : checkFermat 1010 1792 = true := by
  decide +kernel

private lemma fermat38_c2 : checkFermat 1133 3456 = true := by
  decide +kernel

lemma fermat38_not_prime :
    ∀ t ∈ fermat38, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat38_c0 (all_not_prime_cons fermat38_c1 (all_not_prime_cons fermat38_c2 (all_not_prime_nil)))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
