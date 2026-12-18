import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat62 : List (ℕ × ℕ) := [
  (1903, 2818), (1947, 1440), (2018, 1248), (2103, 1728), (2252, 864), (2356, 936),
  (2391, 1296)
]

private lemma fermat62_c0 : checkFermat 1903 2818 = true := by
  decide +kernel

private lemma fermat62_c1 : checkFermat 1947 1440 = true := by
  decide +kernel

private lemma fermat62_c2 : checkFermat 2018 1248 = true := by
  decide +kernel

private lemma fermat62_c3 : checkFermat 2103 1728 = true := by
  decide +kernel

private lemma fermat62_c4 : checkFermat 2252 864 = true := by
  decide +kernel

private lemma fermat62_c5 : checkFermat 2356 936 = true := by
  decide +kernel

private lemma fermat62_c6 : checkFermat 2391 1296 = true := by
  decide +kernel

lemma fermat62_not_prime :
    ∀ t ∈ fermat62, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat62_c0 (all_not_prime_cons fermat62_c1 (all_not_prime_cons fermat62_c2 (all_not_prime_cons fermat62_c3 (all_not_prime_cons fermat62_c4 (all_not_prime_cons fermat62_c5 (all_not_prime_cons fermat62_c6 (all_not_prime_nil)))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
