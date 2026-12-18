import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat66 : List (ℕ × ℕ) := [
  (1874, 1408), (1994, 1200), (2139, 1440), (2183, 2538), (2230, 1056), (2287, 1944),
  (2394, 768)
]

private lemma fermat66_c0 : checkFermat 1874 1408 = true := by
  decide +kernel

private lemma fermat66_c1 : checkFermat 1994 1200 = true := by
  decide +kernel

private lemma fermat66_c2 : checkFermat 2139 1440 = true := by
  decide +kernel

private lemma fermat66_c3 : checkFermat 2183 2538 = true := by
  decide +kernel

private lemma fermat66_c4 : checkFermat 2230 1056 = true := by
  decide +kernel

private lemma fermat66_c5 : checkFermat 2287 1944 = true := by
  decide +kernel

private lemma fermat66_c6 : checkFermat 2394 768 = true := by
  decide +kernel

lemma fermat66_not_prime :
    ∀ t ∈ fermat66, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat66_c0 (all_not_prime_cons fermat66_c1 (all_not_prime_cons fermat66_c2 (all_not_prime_cons fermat66_c3 (all_not_prime_cons fermat66_c4 (all_not_prime_cons fermat66_c5 (all_not_prime_cons fermat66_c6 (all_not_prime_nil)))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
