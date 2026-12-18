import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat57 : List (ℕ × ℕ) := [
  (1302, 864), (1306, 1440), (1524, 960), (1729, 2880), (1767, 1568), (1789, 2508)
]

private lemma fermat57_c0 : checkFermat 1302 864 = true := by
  decide +kernel

private lemma fermat57_c1 : checkFermat 1306 1440 = true := by
  decide +kernel

private lemma fermat57_c2 : checkFermat 1524 960 = true := by
  decide +kernel

private lemma fermat57_c3 : checkFermat 1729 2880 = true := by
  decide +kernel

private lemma fermat57_c4 : checkFermat 1767 1568 = true := by
  decide +kernel

private lemma fermat57_c5 : checkFermat 1789 2508 = true := by
  decide +kernel

lemma fermat57_not_prime :
    ∀ t ∈ fermat57, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat57_c0 (all_not_prime_cons fermat57_c1 (all_not_prime_cons fermat57_c2 (all_not_prime_cons fermat57_c3 (all_not_prime_cons fermat57_c4 (all_not_prime_cons fermat57_c5 (all_not_prime_nil))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
