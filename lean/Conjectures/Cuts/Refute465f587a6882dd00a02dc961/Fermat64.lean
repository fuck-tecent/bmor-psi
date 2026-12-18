import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat64 : List (ℕ × ℕ) := [
  (1818, 880), (1886, 1416), (1922, 960), (2033, 2688), (2054, 1232), (2291, 1920),
  (2367, 1248)
]

private lemma fermat64_c0 : checkFermat 1818 880 = true := by
  decide +kernel

private lemma fermat64_c1 : checkFermat 1886 1416 = true := by
  decide +kernel

private lemma fermat64_c2 : checkFermat 1922 960 = true := by
  decide +kernel

private lemma fermat64_c3 : checkFermat 2033 2688 = true := by
  decide +kernel

private lemma fermat64_c4 : checkFermat 2054 1232 = true := by
  decide +kernel

private lemma fermat64_c5 : checkFermat 2291 1920 = true := by
  decide +kernel

private lemma fermat64_c6 : checkFermat 2367 1248 = true := by
  decide +kernel

lemma fermat64_not_prime :
    ∀ t ∈ fermat64, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat64_c0 (all_not_prime_cons fermat64_c1 (all_not_prime_cons fermat64_c2 (all_not_prime_cons fermat64_c3 (all_not_prime_cons fermat64_c4 (all_not_prime_cons fermat64_c5 (all_not_prime_cons fermat64_c6 (all_not_prime_nil)))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
