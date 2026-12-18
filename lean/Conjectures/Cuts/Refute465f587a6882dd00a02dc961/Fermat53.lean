import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat53 : List (ℕ × ℕ) := [
  (1233, 2324), (1284, 1140), (1301, 3100), (1476, 1080), (1773, 1964)
]

private lemma fermat53_c0 : checkFermat 1233 2324 = true := by
  decide +kernel

private lemma fermat53_c1 : checkFermat 1284 1140 = true := by
  decide +kernel

private lemma fermat53_c2 : checkFermat 1301 3100 = true := by
  decide +kernel

private lemma fermat53_c3 : checkFermat 1476 1080 = true := by
  decide +kernel

private lemma fermat53_c4 : checkFermat 1773 1964 = true := by
  decide +kernel

lemma fermat53_not_prime :
    ∀ t ∈ fermat53, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat53_c0 (all_not_prime_cons fermat53_c1 (all_not_prime_cons fermat53_c2 (all_not_prime_cons fermat53_c3 (all_not_prime_cons fermat53_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
