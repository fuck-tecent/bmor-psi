import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat80 : List (ℕ × ℕ) := [
  (2417, 1840), (2472, 600), (2592, 560), (2614, 960), (2661, 1368), (2683, 2038),
  (2757, 1040), (2827, 1512), (2968, 876), (2974, 792)
]

private lemma fermat80_c0 : checkFermat 2417 1840 = true := by
  decide +kernel

private lemma fermat80_c1 : checkFermat 2472 600 = true := by
  decide +kernel

private lemma fermat80_c2 : checkFermat 2592 560 = true := by
  decide +kernel

private lemma fermat80_c3 : checkFermat 2614 960 = true := by
  decide +kernel

private lemma fermat80_c4 : checkFermat 2661 1368 = true := by
  decide +kernel

private lemma fermat80_c5 : checkFermat 2683 2038 = true := by
  decide +kernel

private lemma fermat80_c6 : checkFermat 2757 1040 = true := by
  decide +kernel

private lemma fermat80_c7 : checkFermat 2827 1512 = true := by
  decide +kernel

private lemma fermat80_c8 : checkFermat 2968 876 = true := by
  decide +kernel

private lemma fermat80_c9 : checkFermat 2974 792 = true := by
  decide +kernel

lemma fermat80_not_prime :
    ∀ t ∈ fermat80, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat80_c0 (all_not_prime_cons fermat80_c1 (all_not_prime_cons fermat80_c2 (all_not_prime_cons fermat80_c3 (all_not_prime_cons fermat80_c4 (all_not_prime_cons fermat80_c5 (all_not_prime_cons fermat80_c6 (all_not_prime_cons fermat80_c7 (all_not_prime_cons fermat80_c8 (all_not_prime_cons fermat80_c9 (all_not_prime_nil))))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
