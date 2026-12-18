import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat15 : List (ℕ × ℕ) := [
  (53, 3696), (193, 3876), (227, 3360), (258, 1440), (592, 1392)
]

private lemma fermat15_c0 : checkFermat 53 3696 = true := by
  decide +kernel

private lemma fermat15_c1 : checkFermat 193 3876 = true := by
  decide +kernel

private lemma fermat15_c2 : checkFermat 227 3360 = true := by
  decide +kernel

private lemma fermat15_c3 : checkFermat 258 1440 = true := by
  decide +kernel

private lemma fermat15_c4 : checkFermat 592 1392 = true := by
  decide +kernel

lemma fermat15_not_prime :
    ∀ t ∈ fermat15, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat15_c0 (all_not_prime_cons fermat15_c1 (all_not_prime_cons fermat15_c2 (all_not_prime_cons fermat15_c3 (all_not_prime_cons fermat15_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
