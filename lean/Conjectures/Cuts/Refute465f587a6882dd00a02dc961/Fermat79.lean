import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat79 : List (ℕ × ℕ) := [
  (2415, 1536), (2462, 896), (2465, 2160), (2620, 1050), (2706, 576), (2816, 952),
  (2865, 1236), (2920, 832), (2933, 1788)
]

private lemma fermat79_c0 : checkFermat 2415 1536 = true := by
  decide +kernel

private lemma fermat79_c1 : checkFermat 2462 896 = true := by
  decide +kernel

private lemma fermat79_c2 : checkFermat 2465 2160 = true := by
  decide +kernel

private lemma fermat79_c3 : checkFermat 2620 1050 = true := by
  decide +kernel

private lemma fermat79_c4 : checkFermat 2706 576 = true := by
  decide +kernel

private lemma fermat79_c5 : checkFermat 2816 952 = true := by
  decide +kernel

private lemma fermat79_c6 : checkFermat 2865 1236 = true := by
  decide +kernel

private lemma fermat79_c7 : checkFermat 2920 832 = true := by
  decide +kernel

private lemma fermat79_c8 : checkFermat 2933 1788 = true := by
  decide +kernel

lemma fermat79_not_prime :
    ∀ t ∈ fermat79, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat79_c0 (all_not_prime_cons fermat79_c1 (all_not_prime_cons fermat79_c2 (all_not_prime_cons fermat79_c3 (all_not_prime_cons fermat79_c4 (all_not_prime_cons fermat79_c5 (all_not_prime_cons fermat79_c6 (all_not_prime_cons fermat79_c7 (all_not_prime_cons fermat79_c8 (all_not_prime_nil)))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
