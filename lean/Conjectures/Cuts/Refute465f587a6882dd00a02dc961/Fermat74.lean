import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat74 : List (ℕ × ℕ) := [
  (1804, 1458), (1938, 896), (2017, 2160), (2067, 1392), (2215, 2376), (2288, 1216),
  (2392, 928)
]

private lemma fermat74_c0 : checkFermat 1804 1458 = true := by
  decide +kernel

private lemma fermat74_c1 : checkFermat 1938 896 = true := by
  decide +kernel

private lemma fermat74_c2 : checkFermat 2017 2160 = true := by
  decide +kernel

private lemma fermat74_c3 : checkFermat 2067 1392 = true := by
  decide +kernel

private lemma fermat74_c4 : checkFermat 2215 2376 = true := by
  decide +kernel

private lemma fermat74_c5 : checkFermat 2288 1216 = true := by
  decide +kernel

private lemma fermat74_c6 : checkFermat 2392 928 = true := by
  decide +kernel

lemma fermat74_not_prime :
    ∀ t ∈ fermat74, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat74_c0 (all_not_prime_cons fermat74_c1 (all_not_prime_cons fermat74_c2 (all_not_prime_cons fermat74_c3 (all_not_prime_cons fermat74_c4 (all_not_prime_cons fermat74_c5 (all_not_prime_cons fermat74_c6 (all_not_prime_nil)))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
