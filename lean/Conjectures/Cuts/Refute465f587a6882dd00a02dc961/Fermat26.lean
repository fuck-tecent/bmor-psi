import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat26 : List (ℕ × ℕ) := [
  (790, 1964), (832, 1552), (1003, 3718), (1119, 2400)
]

private lemma fermat26_c0 : checkFermat 790 1964 = true := by
  decide +kernel

private lemma fermat26_c1 : checkFermat 832 1552 = true := by
  decide +kernel

private lemma fermat26_c2 : checkFermat 1003 3718 = true := by
  decide +kernel

private lemma fermat26_c3 : checkFermat 1119 2400 = true := by
  decide +kernel

lemma fermat26_not_prime :
    ∀ t ∈ fermat26, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat26_c0 (all_not_prime_cons fermat26_c1 (all_not_prime_cons fermat26_c2 (all_not_prime_cons fermat26_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
