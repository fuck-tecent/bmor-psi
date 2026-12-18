import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat35 : List (ℕ × ℕ) := [
  (625, 3840), (694, 1872), (1177, 2832)
]

private lemma fermat35_c0 : checkFermat 625 3840 = true := by
  decide +kernel

private lemma fermat35_c1 : checkFermat 694 1872 = true := by
  decide +kernel

private lemma fermat35_c2 : checkFermat 1177 2832 = true := by
  decide +kernel

lemma fermat35_not_prime :
    ∀ t ∈ fermat35, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat35_c0 (all_not_prime_cons fermat35_c1 (all_not_prime_cons fermat35_c2 (all_not_prime_nil)))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
