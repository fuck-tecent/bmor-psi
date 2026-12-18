import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat67 : List (ℕ × ℕ) := [
  (1827, 1536), (1979, 2520), (2217, 1328), (2227, 1992), (2272, 840), (2318, 1200),
  (2332, 952)
]

private lemma fermat67_c0 : checkFermat 1827 1536 = true := by
  decide +kernel

private lemma fermat67_c1 : checkFermat 1979 2520 = true := by
  decide +kernel

private lemma fermat67_c2 : checkFermat 2217 1328 = true := by
  decide +kernel

private lemma fermat67_c3 : checkFermat 2227 1992 = true := by
  decide +kernel

private lemma fermat67_c4 : checkFermat 2272 840 = true := by
  decide +kernel

private lemma fermat67_c5 : checkFermat 2318 1200 = true := by
  decide +kernel

private lemma fermat67_c6 : checkFermat 2332 952 = true := by
  decide +kernel

lemma fermat67_not_prime :
    ∀ t ∈ fermat67, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat67_c0 (all_not_prime_cons fermat67_c1 (all_not_prime_cons fermat67_c2 (all_not_prime_cons fermat67_c3 (all_not_prime_cons fermat67_c4 (all_not_prime_cons fermat67_c5 (all_not_prime_cons fermat67_c6 (all_not_prime_nil)))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
