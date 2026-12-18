import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat13 : List (ℕ × ℕ) := [
  (28, 2346), (412, 1720), (523, 3456), (537, 2160), (557, 2688)
]

private lemma fermat13_c0 : checkFermat 28 2346 = true := by
  decide +kernel

private lemma fermat13_c1 : checkFermat 412 1720 = true := by
  decide +kernel

private lemma fermat13_c2 : checkFermat 523 3456 = true := by
  decide +kernel

private lemma fermat13_c3 : checkFermat 537 2160 = true := by
  decide +kernel

private lemma fermat13_c4 : checkFermat 557 2688 = true := by
  decide +kernel

lemma fermat13_not_prime :
    ∀ t ∈ fermat13, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat13_c0 (all_not_prime_cons fermat13_c1 (all_not_prime_cons fermat13_c2 (all_not_prime_cons fermat13_c3 (all_not_prime_cons fermat13_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
