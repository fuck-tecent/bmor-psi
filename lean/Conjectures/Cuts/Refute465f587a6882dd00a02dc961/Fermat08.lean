import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat08 : List (ℕ × ℕ) := [
  (122, 1760), (132, 1152), (283, 4224), (386, 2160), (591, 2592)
]

private lemma fermat08_c0 : checkFermat 122 1760 = true := by
  decide +kernel

private lemma fermat08_c1 : checkFermat 132 1152 = true := by
  decide +kernel

private lemma fermat08_c2 : checkFermat 283 4224 = true := by
  decide +kernel

private lemma fermat08_c3 : checkFermat 386 2160 = true := by
  decide +kernel

private lemma fermat08_c4 : checkFermat 591 2592 = true := by
  decide +kernel

lemma fermat08_not_prime :
    ∀ t ∈ fermat08, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat08_c0 (all_not_prime_cons fermat08_c1 (all_not_prime_cons fermat08_c2 (all_not_prime_cons fermat08_c3 (all_not_prime_cons fermat08_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
