import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat48 : List (ℕ × ℕ) := [
  (1210, 1752), (1332, 896), (1407, 1536), (1419, 2196), (1601, 3120), (1686, 880)
]

private lemma fermat48_c0 : checkFermat 1210 1752 = true := by
  decide +kernel

private lemma fermat48_c1 : checkFermat 1332 896 = true := by
  decide +kernel

private lemma fermat48_c2 : checkFermat 1407 1536 = true := by
  decide +kernel

private lemma fermat48_c3 : checkFermat 1419 2196 = true := by
  decide +kernel

private lemma fermat48_c4 : checkFermat 1601 3120 = true := by
  decide +kernel

private lemma fermat48_c5 : checkFermat 1686 880 = true := by
  decide +kernel

lemma fermat48_not_prime :
    ∀ t ∈ fermat48, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat48_c0 (all_not_prime_cons fermat48_c1 (all_not_prime_cons fermat48_c2 (all_not_prime_cons fermat48_c3 (all_not_prime_cons fermat48_c4 (all_not_prime_cons fermat48_c5 (all_not_prime_nil))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
