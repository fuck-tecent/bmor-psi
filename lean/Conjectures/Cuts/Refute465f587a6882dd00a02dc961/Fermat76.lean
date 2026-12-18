import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat76 : List (ℕ × ℕ) := [
  (2412, 480), (2455, 2266), (2507, 1768), (2529, 1344), (2619, 1400), (2668, 936),
  (2700, 672), (2811, 1008), (2822, 720), (2884, 918)
]

private lemma fermat76_c0 : checkFermat 2412 480 = true := by
  decide +kernel

private lemma fermat76_c1 : checkFermat 2455 2266 = true := by
  decide +kernel

private lemma fermat76_c2 : checkFermat 2507 1768 = true := by
  decide +kernel

private lemma fermat76_c3 : checkFermat 2529 1344 = true := by
  decide +kernel

private lemma fermat76_c4 : checkFermat 2619 1400 = true := by
  decide +kernel

private lemma fermat76_c5 : checkFermat 2668 936 = true := by
  decide +kernel

private lemma fermat76_c6 : checkFermat 2700 672 = true := by
  decide +kernel

private lemma fermat76_c7 : checkFermat 2811 1008 = true := by
  decide +kernel

private lemma fermat76_c8 : checkFermat 2822 720 = true := by
  decide +kernel

private lemma fermat76_c9 : checkFermat 2884 918 = true := by
  decide +kernel

lemma fermat76_not_prime :
    ∀ t ∈ fermat76, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat76_c0 (all_not_prime_cons fermat76_c1 (all_not_prime_cons fermat76_c2 (all_not_prime_cons fermat76_c3 (all_not_prime_cons fermat76_c4 (all_not_prime_cons fermat76_c5 (all_not_prime_cons fermat76_c6 (all_not_prime_cons fermat76_c7 (all_not_prime_cons fermat76_c8 (all_not_prime_cons fermat76_c9 (all_not_prime_nil))))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
