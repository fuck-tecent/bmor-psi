import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat60 : List (ℕ × ℕ) := [
  (1337, 2704), (1386, 1104), (1462, 1296), (1520, 1600), (1793, 2800)
]

private lemma fermat60_c0 : checkFermat 1337 2704 = true := by
  decide +kernel

private lemma fermat60_c1 : checkFermat 1386 1104 = true := by
  decide +kernel

private lemma fermat60_c2 : checkFermat 1462 1296 = true := by
  decide +kernel

private lemma fermat60_c3 : checkFermat 1520 1600 = true := by
  decide +kernel

private lemma fermat60_c4 : checkFermat 1793 2800 = true := by
  decide +kernel

lemma fermat60_not_prime :
    ∀ t ∈ fermat60, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat60_c0 (all_not_prime_cons fermat60_c1 (all_not_prime_cons fermat60_c2 (all_not_prime_cons fermat60_c3 (all_not_prime_cons fermat60_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
