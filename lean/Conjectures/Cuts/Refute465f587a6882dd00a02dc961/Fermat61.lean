import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat61 : List (ℕ × ℕ) := [
  (1631, 2800), (1678, 1520), (1732, 1056), (1739, 2808), (1796, 1080)
]

private lemma fermat61_c0 : checkFermat 1631 2800 = true := by
  decide +kernel

private lemma fermat61_c1 : checkFermat 1678 1520 = true := by
  decide +kernel

private lemma fermat61_c2 : checkFermat 1732 1056 = true := by
  decide +kernel

private lemma fermat61_c3 : checkFermat 1739 2808 = true := by
  decide +kernel

private lemma fermat61_c4 : checkFermat 1796 1080 = true := by
  decide +kernel

lemma fermat61_not_prime :
    ∀ t ∈ fermat61, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat61_c0 (all_not_prime_cons fermat61_c1 (all_not_prime_cons fermat61_c2 (all_not_prime_cons fermat61_c3 (all_not_prime_cons fermat61_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
