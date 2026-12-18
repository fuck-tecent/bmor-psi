import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat58 : List (ℕ × ℕ) := [
  (1242, 896), (1244, 1656), (1257, 1440), (1447, 2600), (1554, 960), (1735, 2856)
]

private lemma fermat58_c0 : checkFermat 1242 896 = true := by
  decide +kernel

private lemma fermat58_c1 : checkFermat 1244 1656 = true := by
  decide +kernel

private lemma fermat58_c2 : checkFermat 1257 1440 = true := by
  decide +kernel

private lemma fermat58_c3 : checkFermat 1447 2600 = true := by
  decide +kernel

private lemma fermat58_c4 : checkFermat 1554 960 = true := by
  decide +kernel

private lemma fermat58_c5 : checkFermat 1735 2856 = true := by
  decide +kernel

lemma fermat58_not_prime :
    ∀ t ∈ fermat58, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat58_c0 (all_not_prime_cons fermat58_c1 (all_not_prime_cons fermat58_c2 (all_not_prime_cons fermat58_c3 (all_not_prime_cons fermat58_c4 (all_not_prime_cons fermat58_c5 (all_not_prime_nil))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
