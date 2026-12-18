import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat47 : List (ℕ × ℕ) := [
  (1236, 984), (1280, 1720), (1397, 2160), (1424, 1536), (1553, 3168)
]

private lemma fermat47_c0 : checkFermat 1236 984 = true := by
  decide +kernel

private lemma fermat47_c1 : checkFermat 1280 1720 = true := by
  decide +kernel

private lemma fermat47_c2 : checkFermat 1397 2160 = true := by
  decide +kernel

private lemma fermat47_c3 : checkFermat 1424 1536 = true := by
  decide +kernel

private lemma fermat47_c4 : checkFermat 1553 3168 = true := by
  decide +kernel

lemma fermat47_not_prime :
    ∀ t ∈ fermat47, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat47_c0 (all_not_prime_cons fermat47_c1 (all_not_prime_cons fermat47_c2 (all_not_prime_cons fermat47_c3 (all_not_prime_cons fermat47_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
