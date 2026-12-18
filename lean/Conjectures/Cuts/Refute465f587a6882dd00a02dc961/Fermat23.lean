import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat23 : List (ℕ × ℕ) := [
  (620, 1752), (724, 1998), (805, 3916), (1059, 2160)
]

private lemma fermat23_c0 : checkFermat 620 1752 = true := by
  decide +kernel

private lemma fermat23_c1 : checkFermat 724 1998 = true := by
  decide +kernel

private lemma fermat23_c2 : checkFermat 805 3916 = true := by
  decide +kernel

private lemma fermat23_c3 : checkFermat 1059 2160 = true := by
  decide +kernel

lemma fermat23_not_prime :
    ∀ t ∈ fermat23, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat23_c0 (all_not_prime_cons fermat23_c1 (all_not_prime_cons fermat23_c2 (all_not_prime_cons fermat23_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
