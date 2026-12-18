import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat21 : List (ℕ × ℕ) := [
  (688, 2016), (715, 4006), (921, 2160), (1136, 1620)
]

private lemma fermat21_c0 : checkFermat 688 2016 = true := by
  decide +kernel

private lemma fermat21_c1 : checkFermat 715 4006 = true := by
  decide +kernel

private lemma fermat21_c2 : checkFermat 921 2160 = true := by
  decide +kernel

private lemma fermat21_c3 : checkFermat 1136 1620 = true := by
  decide +kernel

lemma fermat21_not_prime :
    ∀ t ∈ fermat21, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat21_c0 (all_not_prime_cons fermat21_c1 (all_not_prime_cons fermat21_c2 (all_not_prime_cons fermat21_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
