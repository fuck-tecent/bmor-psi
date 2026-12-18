import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat87 : List (ℕ × ℕ) := [
  (3007, 1176), (3029, 1692), (3033, 1124), (3056, 672), (3091, 1392), (3094, 720),
  (3120, 528), (3189, 864), (3217, 1008), (3464, 576), (3501, 720), (3512, 440),
  (3528, 396), (3539, 936)
]

private lemma fermat87_c0 : checkFermat 3007 1176 = true := by
  decide +kernel

private lemma fermat87_c1 : checkFermat 3029 1692 = true := by
  decide +kernel

private lemma fermat87_c2 : checkFermat 3033 1124 = true := by
  decide +kernel

private lemma fermat87_c3 : checkFermat 3056 672 = true := by
  decide +kernel

private lemma fermat87_c4 : checkFermat 3091 1392 = true := by
  decide +kernel

private lemma fermat87_c5 : checkFermat 3094 720 = true := by
  decide +kernel

private lemma fermat87_c6 : checkFermat 3120 528 = true := by
  decide +kernel

private lemma fermat87_c7 : checkFermat 3189 864 = true := by
  decide +kernel

private lemma fermat87_c8 : checkFermat 3217 1008 = true := by
  decide +kernel

private lemma fermat87_c9 : checkFermat 3464 576 = true := by
  decide +kernel

private lemma fermat87_c10 : checkFermat 3501 720 = true := by
  decide +kernel

private lemma fermat87_c11 : checkFermat 3512 440 = true := by
  decide +kernel

private lemma fermat87_c12 : checkFermat 3528 396 = true := by
  decide +kernel

private lemma fermat87_c13 : checkFermat 3539 936 = true := by
  decide +kernel

lemma fermat87_not_prime :
    ∀ t ∈ fermat87, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat87_c0 (all_not_prime_cons fermat87_c1 (all_not_prime_cons fermat87_c2 (all_not_prime_cons fermat87_c3 (all_not_prime_cons fermat87_c4 (all_not_prime_cons fermat87_c5 (all_not_prime_cons fermat87_c6 (all_not_prime_cons fermat87_c7 (all_not_prime_cons fermat87_c8 (all_not_prime_cons fermat87_c9 (all_not_prime_cons fermat87_c10 (all_not_prime_cons fermat87_c11 (all_not_prime_cons fermat87_c12 (all_not_prime_cons fermat87_c13 (all_not_prime_nil))))))))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
