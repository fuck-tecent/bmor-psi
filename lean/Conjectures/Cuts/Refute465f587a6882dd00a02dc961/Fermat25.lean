import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat25 : List (ℕ × ℕ) := [
  (658, 2016), (953, 3768), (1102, 1440), (1149, 2376)
]

private lemma fermat25_c0 : checkFermat 658 2016 = true := by
  decide +kernel

private lemma fermat25_c1 : checkFermat 953 3768 = true := by
  decide +kernel

private lemma fermat25_c2 : checkFermat 1102 1440 = true := by
  decide +kernel

private lemma fermat25_c3 : checkFermat 1149 2376 = true := by
  decide +kernel

lemma fermat25_not_prime :
    ∀ t ∈ fermat25, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat25_c0 (all_not_prime_cons fermat25_c1 (all_not_prime_cons fermat25_c2 (all_not_prime_cons fermat25_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
