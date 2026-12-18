import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat88 : List (ℕ × ℕ) := [
  (3000, 480), (3041, 1640), (3068, 826), (3176, 772), (3203, 1260), (3226, 640),
  (3250, 704), (3293, 1428), (3336, 360), (3347, 1000), (3375, 896), (3380, 600),
  (3448, 504), (3523, 1080)
]

private lemma fermat88_c0 : checkFermat 3000 480 = true := by
  decide +kernel

private lemma fermat88_c1 : checkFermat 3041 1640 = true := by
  decide +kernel

private lemma fermat88_c2 : checkFermat 3068 826 = true := by
  decide +kernel

private lemma fermat88_c3 : checkFermat 3176 772 = true := by
  decide +kernel

private lemma fermat88_c4 : checkFermat 3203 1260 = true := by
  decide +kernel

private lemma fermat88_c5 : checkFermat 3226 640 = true := by
  decide +kernel

private lemma fermat88_c6 : checkFermat 3250 704 = true := by
  decide +kernel

private lemma fermat88_c7 : checkFermat 3293 1428 = true := by
  decide +kernel

private lemma fermat88_c8 : checkFermat 3336 360 = true := by
  decide +kernel

private lemma fermat88_c9 : checkFermat 3347 1000 = true := by
  decide +kernel

private lemma fermat88_c10 : checkFermat 3375 896 = true := by
  decide +kernel

private lemma fermat88_c11 : checkFermat 3380 600 = true := by
  decide +kernel

private lemma fermat88_c12 : checkFermat 3448 504 = true := by
  decide +kernel

private lemma fermat88_c13 : checkFermat 3523 1080 = true := by
  decide +kernel

lemma fermat88_not_prime :
    ∀ t ∈ fermat88, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat88_c0 (all_not_prime_cons fermat88_c1 (all_not_prime_cons fermat88_c2 (all_not_prime_cons fermat88_c3 (all_not_prime_cons fermat88_c4 (all_not_prime_cons fermat88_c5 (all_not_prime_cons fermat88_c6 (all_not_prime_cons fermat88_c7 (all_not_prime_cons fermat88_c8 (all_not_prime_cons fermat88_c9 (all_not_prime_cons fermat88_c10 (all_not_prime_cons fermat88_c11 (all_not_prime_cons fermat88_c12 (all_not_prime_cons fermat88_c13 (all_not_prime_nil))))))))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
