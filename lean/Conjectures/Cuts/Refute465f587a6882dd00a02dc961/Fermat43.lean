import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat43 : List (ℕ × ℕ) := [
  (614, 1872), (690, 1152), (725, 3420), (781, 3372)
]

private lemma fermat43_c0 : checkFermat 614 1872 = true := by
  decide +kernel

private lemma fermat43_c1 : checkFermat 690 1152 = true := by
  decide +kernel

private lemma fermat43_c2 : checkFermat 725 3420 = true := by
  decide +kernel

private lemma fermat43_c3 : checkFermat 781 3372 = true := by
  decide +kernel

lemma fermat43_not_prime :
    ∀ t ∈ fermat43, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat43_c0 (all_not_prime_cons fermat43_c1 (all_not_prime_cons fermat43_c2 (all_not_prime_cons fermat43_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
