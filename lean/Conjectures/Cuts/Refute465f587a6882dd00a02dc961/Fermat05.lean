import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat05 : List (ℕ × ℕ) := [
  (323, 4264), (351, 2760), (417, 1920), (528, 1392), (552, 1104)
]

private lemma fermat05_c0 : checkFermat 323 4264 = true := by
  decide +kernel

private lemma fermat05_c1 : checkFermat 351 2760 = true := by
  decide +kernel

private lemma fermat05_c2 : checkFermat 417 1920 = true := by
  decide +kernel

private lemma fermat05_c3 : checkFermat 528 1392 = true := by
  decide +kernel

private lemma fermat05_c4 : checkFermat 552 1104 = true := by
  decide +kernel

lemma fermat05_not_prime :
    ∀ t ∈ fermat05, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat05_c0 (all_not_prime_cons fermat05_c1 (all_not_prime_cons fermat05_c2 (all_not_prime_cons fermat05_c3 (all_not_prime_cons fermat05_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
