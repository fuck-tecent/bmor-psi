import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat54 : List (ℕ × ℕ) := [
  (1450, 1632), (1688, 1440), (1759, 2962), (1776, 980), (1787, 2344)
]

private lemma fermat54_c0 : checkFermat 1450 1632 = true := by
  decide +kernel

private lemma fermat54_c1 : checkFermat 1688 1440 = true := by
  decide +kernel

private lemma fermat54_c2 : checkFermat 1759 2962 = true := by
  decide +kernel

private lemma fermat54_c3 : checkFermat 1776 980 = true := by
  decide +kernel

private lemma fermat54_c4 : checkFermat 1787 2344 = true := by
  decide +kernel

lemma fermat54_not_prime :
    ∀ t ∈ fermat54, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat54_c0 (all_not_prime_cons fermat54_c1 (all_not_prime_cons fermat54_c2 (all_not_prime_cons fermat54_c3 (all_not_prime_cons fermat54_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
