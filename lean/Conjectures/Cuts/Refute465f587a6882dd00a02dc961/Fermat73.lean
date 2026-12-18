import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat73 : List (ℕ × ℕ) := [
  (1954, 1376), (1962, 704), (2071, 2400), (2104, 960), (2184, 828), (2251, 2112),
  (2270, 1224), (2343, 1440)
]

private lemma fermat73_c0 : checkFermat 1954 1376 = true := by
  decide +kernel

private lemma fermat73_c1 : checkFermat 1962 704 = true := by
  decide +kernel

private lemma fermat73_c2 : checkFermat 2071 2400 = true := by
  decide +kernel

private lemma fermat73_c3 : checkFermat 2104 960 = true := by
  decide +kernel

private lemma fermat73_c4 : checkFermat 2184 828 = true := by
  decide +kernel

private lemma fermat73_c5 : checkFermat 2251 2112 = true := by
  decide +kernel

private lemma fermat73_c6 : checkFermat 2270 1224 = true := by
  decide +kernel

private lemma fermat73_c7 : checkFermat 2343 1440 = true := by
  decide +kernel

lemma fermat73_not_prime :
    ∀ t ∈ fermat73, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat73_c0 (all_not_prime_cons fermat73_c1 (all_not_prime_cons fermat73_c2 (all_not_prime_cons fermat73_c3 (all_not_prime_cons fermat73_c4 (all_not_prime_cons fermat73_c5 (all_not_prime_cons fermat73_c6 (all_not_prime_cons fermat73_c7 (all_not_prime_nil))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
