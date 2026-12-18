import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat00 : List (ℕ × ℕ) := [
  (92, 1848), (148, 2286), (501, 2376), (583, 4138)
]

private lemma fermat00_c0 : checkFermat 92 1848 = true := by
  decide +kernel

private lemma fermat00_c1 : checkFermat 148 2286 = true := by
  decide +kernel

private lemma fermat00_c2 : checkFermat 501 2376 = true := by
  decide +kernel

private lemma fermat00_c3 : checkFermat 583 4138 = true := by
  decide +kernel

lemma fermat00_not_prime :
    ∀ t ∈ fermat00, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat00_c0 (all_not_prime_cons fermat00_c1 (all_not_prime_cons fermat00_c2 (all_not_prime_cons fermat00_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
