import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat37 : List (ℕ × ℕ) := [
  (786, 1280), (796, 1800), (1039, 3528), (1087, 2904)
]

private lemma fermat37_c0 : checkFermat 786 1280 = true := by
  decide +kernel

private lemma fermat37_c1 : checkFermat 796 1800 = true := by
  decide +kernel

private lemma fermat37_c2 : checkFermat 1039 3528 = true := by
  decide +kernel

private lemma fermat37_c3 : checkFermat 1087 2904 = true := by
  decide +kernel

lemma fermat37_not_prime :
    ∀ t ∈ fermat37, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat37_c0 (all_not_prime_cons fermat37_c1 (all_not_prime_cons fermat37_c2 (all_not_prime_cons fermat37_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
