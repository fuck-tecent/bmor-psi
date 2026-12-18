import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat71 : List (ℕ × ℕ) := [
  (1802, 1152), (2048, 1140), (2147, 2040), (2199, 1624), (2214, 720), (2231, 2392),
  (2265, 1296)
]

private lemma fermat71_c0 : checkFermat 1802 1152 = true := by
  decide +kernel

private lemma fermat71_c1 : checkFermat 2048 1140 = true := by
  decide +kernel

private lemma fermat71_c2 : checkFermat 2147 2040 = true := by
  decide +kernel

private lemma fermat71_c3 : checkFermat 2199 1624 = true := by
  decide +kernel

private lemma fermat71_c4 : checkFermat 2214 720 = true := by
  decide +kernel

private lemma fermat71_c5 : checkFermat 2231 2392 = true := by
  decide +kernel

private lemma fermat71_c6 : checkFermat 2265 1296 = true := by
  decide +kernel

lemma fermat71_not_prime :
    ∀ t ∈ fermat71, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat71_c0 (all_not_prime_cons fermat71_c1 (all_not_prime_cons fermat71_c2 (all_not_prime_cons fermat71_c3 (all_not_prime_cons fermat71_c4 (all_not_prime_cons fermat71_c5 (all_not_prime_cons fermat71_c6 (all_not_prime_nil)))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
