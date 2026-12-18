import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat41 : List (ℕ × ℕ) := [
  (607, 3288), (652, 1440), (1069, 3360), (1198, 1760)
]

private lemma fermat41_c0 : checkFermat 607 3288 = true := by
  decide +kernel

private lemma fermat41_c1 : checkFermat 652 1440 = true := by
  decide +kernel

private lemma fermat41_c2 : checkFermat 1069 3360 = true := by
  decide +kernel

private lemma fermat41_c3 : checkFermat 1198 1760 = true := by
  decide +kernel

lemma fermat41_not_prime :
    ∀ t ∈ fermat41, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat41_c0 (all_not_prime_cons fermat41_c1 (all_not_prime_cons fermat41_c2 (all_not_prime_cons fermat41_c3 (all_not_prime_nil))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
