import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat69 : List (ℕ × ℕ) := [
  (1807, 2080), (1842, 768), (2086, 1316), (2115, 1560), (2138, 1152), (2281, 2440),
  (2366, 1080)
]

private lemma fermat69_c0 : checkFermat 1807 2080 = true := by
  decide +kernel

private lemma fermat69_c1 : checkFermat 1842 768 = true := by
  decide +kernel

private lemma fermat69_c2 : checkFermat 2086 1316 = true := by
  decide +kernel

private lemma fermat69_c3 : checkFermat 2115 1560 = true := by
  decide +kernel

private lemma fermat69_c4 : checkFermat 2138 1152 = true := by
  decide +kernel

private lemma fermat69_c5 : checkFermat 2281 2440 = true := by
  decide +kernel

private lemma fermat69_c6 : checkFermat 2366 1080 = true := by
  decide +kernel

lemma fermat69_not_prime :
    ∀ t ∈ fermat69, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat69_c0 (all_not_prime_cons fermat69_c1 (all_not_prime_cons fermat69_c2 (all_not_prime_cons fermat69_c3 (all_not_prime_cons fermat69_c4 (all_not_prime_cons fermat69_c5 (all_not_prime_cons fermat69_c6 (all_not_prime_nil)))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
