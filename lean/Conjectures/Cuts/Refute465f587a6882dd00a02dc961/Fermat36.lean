import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat36 : List (ℕ × ℕ) := [
  (766, 1848), (960, 1080), (1073, 3520), (1127, 2872)
]

private lemma fermat36_c0 : checkFermat 766 1848 = true := by
  decide +kernel

private lemma fermat36_c1 : checkFermat 960 1080 = true := by
  decide +kernel

private lemma fermat36_c2 : checkFermat 1073 3520 = true := by
  decide +kernel

private lemma fermat36_c3 : checkFermat 1127 2872 = true := by
  decide +kernel

lemma fermat36_not_prime :
    ∀ t ∈ fermat36, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat36_c0 (all_not_prime_cons fermat36_c1 (all_not_prime_cons fermat36_c2 (all_not_prime_cons fermat36_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
