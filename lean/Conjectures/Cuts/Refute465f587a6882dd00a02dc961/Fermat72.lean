import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat72 : List (ℕ × ℕ) := [
  (1908, 792), (2102, 1040), (2169, 1584), (2204, 1258), (2293, 2076), (2345, 2376),
  (2374, 1172)
]

private lemma fermat72_c0 : checkFermat 1908 792 = true := by
  decide +kernel

private lemma fermat72_c1 : checkFermat 2102 1040 = true := by
  decide +kernel

private lemma fermat72_c2 : checkFermat 2169 1584 = true := by
  decide +kernel

private lemma fermat72_c3 : checkFermat 2204 1258 = true := by
  decide +kernel

private lemma fermat72_c4 : checkFermat 2293 2076 = true := by
  decide +kernel

private lemma fermat72_c5 : checkFermat 2345 2376 = true := by
  decide +kernel

private lemma fermat72_c6 : checkFermat 2374 1172 = true := by
  decide +kernel

lemma fermat72_not_prime :
    ∀ t ∈ fermat72, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat72_c0 (all_not_prime_cons fermat72_c1 (all_not_prime_cons fermat72_c2 (all_not_prime_cons fermat72_c3 (all_not_prime_cons fermat72_c4 (all_not_prime_cons fermat72_c5 (all_not_prime_cons fermat72_c6 (all_not_prime_nil)))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
