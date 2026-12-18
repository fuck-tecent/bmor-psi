import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat70 : List (ℕ × ℕ) := [
  (1824, 792), (1936, 1188), (2177, 2032), (2188, 1080), (2224, 1248), (2301, 1608),
  (2305, 2416)
]

private lemma fermat70_c0 : checkFermat 1824 792 = true := by
  decide +kernel

private lemma fermat70_c1 : checkFermat 1936 1188 = true := by
  decide +kernel

private lemma fermat70_c2 : checkFermat 2177 2032 = true := by
  decide +kernel

private lemma fermat70_c3 : checkFermat 2188 1080 = true := by
  decide +kernel

private lemma fermat70_c4 : checkFermat 2224 1248 = true := by
  decide +kernel

private lemma fermat70_c5 : checkFermat 2301 1608 = true := by
  decide +kernel

private lemma fermat70_c6 : checkFermat 2305 2416 = true := by
  decide +kernel

lemma fermat70_not_prime :
    ∀ t ∈ fermat70, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat70_c0 (all_not_prime_cons fermat70_c1 (all_not_prime_cons fermat70_c2 (all_not_prime_cons fermat70_c3 (all_not_prime_cons fermat70_c4 (all_not_prime_cons fermat70_c5 (all_not_prime_cons fermat70_c6 (all_not_prime_nil)))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
