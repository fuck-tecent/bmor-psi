import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat28 : List (ℕ × ℕ) := [
  (745, 3840), (752, 1584), (849, 2580), (1046, 1836)
]

private lemma fermat28_c0 : checkFermat 745 3840 = true := by
  decide +kernel

private lemma fermat28_c1 : checkFermat 752 1584 = true := by
  decide +kernel

private lemma fermat28_c2 : checkFermat 849 2580 = true := by
  decide +kernel

private lemma fermat28_c3 : checkFermat 1046 1836 = true := by
  decide +kernel

lemma fermat28_not_prime :
    ∀ t ∈ fermat28, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat28_c0 (all_not_prime_cons fermat28_c1 (all_not_prime_cons fermat28_c2 (all_not_prime_cons fermat28_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
