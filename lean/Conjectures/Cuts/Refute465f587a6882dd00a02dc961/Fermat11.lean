import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat11 : List (ℕ × ℕ) := [
  (78, 1512), (134, 2160), (321, 2916), (389, 3708), (470, 2124)
]

private lemma fermat11_c0 : checkFermat 78 1512 = true := by
  decide +kernel

private lemma fermat11_c1 : checkFermat 134 2160 = true := by
  decide +kernel

private lemma fermat11_c2 : checkFermat 321 2916 = true := by
  decide +kernel

private lemma fermat11_c3 : checkFermat 389 3708 = true := by
  decide +kernel

private lemma fermat11_c4 : checkFermat 470 2124 = true := by
  decide +kernel

lemma fermat11_not_prime :
    ∀ t ∈ fermat11, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat11_c0 (all_not_prime_cons fermat11_c1 (all_not_prime_cons fermat11_c2 (all_not_prime_cons fermat11_c3 (all_not_prime_cons fermat11_c4 (all_not_prime_nil)))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
