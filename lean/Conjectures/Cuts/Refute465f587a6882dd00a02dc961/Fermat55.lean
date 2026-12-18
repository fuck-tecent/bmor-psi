import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat55 : List (ℕ × ℕ) := [
  (1212, 864), (1408, 1656), (1619, 2968), (1663, 2376), (1680, 936), (1766, 1476)
]

private lemma fermat55_c0 : checkFermat 1212 864 = true := by
  decide +kernel

private lemma fermat55_c1 : checkFermat 1408 1656 = true := by
  decide +kernel

private lemma fermat55_c2 : checkFermat 1619 2968 = true := by
  decide +kernel

private lemma fermat55_c3 : checkFermat 1663 2376 = true := by
  decide +kernel

private lemma fermat55_c4 : checkFermat 1680 936 = true := by
  decide +kernel

private lemma fermat55_c5 : checkFermat 1766 1476 = true := by
  decide +kernel

lemma fermat55_not_prime :
    ∀ t ∈ fermat55, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat55_c0 (all_not_prime_cons fermat55_c1 (all_not_prime_cons fermat55_c2 (all_not_prime_cons fermat55_c3 (all_not_prime_cons fermat55_c4 (all_not_prime_cons fermat55_c5 (all_not_prime_nil))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
