import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat16 : List (ℕ × ℕ) := [
  (109, 3948), (289, 3600), (494, 1800), (560, 2080)
]

private lemma fermat16_c0 : checkFermat 109 3948 = true := by
  decide +kernel

private lemma fermat16_c1 : checkFermat 289 3600 = true := by
  decide +kernel

private lemma fermat16_c2 : checkFermat 494 1800 = true := by
  decide +kernel

private lemma fermat16_c3 : checkFermat 560 2080 = true := by
  decide +kernel

lemma fermat16_not_prime :
    ∀ t ∈ fermat16, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat16_c0 (all_not_prime_cons fermat16_c1 (all_not_prime_cons fermat16_c2 (all_not_prime_cons fermat16_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
