import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat52 : List (ℕ × ℕ) := [
  (1308, 1136), (1311, 2268), (1374, 1080), (1525, 3036), (1695, 2016)
]

private lemma fermat52_c0 : checkFermat 1308 1136 = true := by
  decide +kernel

private lemma fermat52_c1 : checkFermat 1311 2268 = true := by
  decide +kernel

private lemma fermat52_c2 : checkFermat 1374 1080 = true := by
  decide +kernel

private lemma fermat52_c3 : checkFermat 1525 3036 = true := by
  decide +kernel

private lemma fermat52_c4 : checkFermat 1695 2016 = true := by
  decide +kernel

lemma fermat52_not_prime :
    ∀ t ∈ fermat52, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat52_c0 (all_not_prime_cons fermat52_c1 (all_not_prime_cons fermat52_c2 (all_not_prime_cons fermat52_c3 (all_not_prime_cons fermat52_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
