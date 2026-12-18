import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat85 : List (ℕ × ℕ) := [
  (2599, 1920), (2709, 1200), (2770, 960), (2782, 768), (2783, 1656), (2821, 1900),
  (2841, 1080), (2962, 640), (2997, 880)
]

private lemma fermat85_c0 : checkFermat 2599 1920 = true := by
  decide +kernel

private lemma fermat85_c1 : checkFermat 2709 1200 = true := by
  decide +kernel

private lemma fermat85_c2 : checkFermat 2770 960 = true := by
  decide +kernel

private lemma fermat85_c3 : checkFermat 2782 768 = true := by
  decide +kernel

private lemma fermat85_c4 : checkFermat 2783 1656 = true := by
  decide +kernel

private lemma fermat85_c5 : checkFermat 2821 1900 = true := by
  decide +kernel

private lemma fermat85_c6 : checkFermat 2841 1080 = true := by
  decide +kernel

private lemma fermat85_c7 : checkFermat 2962 640 = true := by
  decide +kernel

private lemma fermat85_c8 : checkFermat 2997 880 = true := by
  decide +kernel

lemma fermat85_not_prime :
    ∀ t ∈ fermat85, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat85_c0 (all_not_prime_cons fermat85_c1 (all_not_prime_cons fermat85_c2 (all_not_prime_cons fermat85_c3 (all_not_prime_cons fermat85_c4 (all_not_prime_cons fermat85_c5 (all_not_prime_cons fermat85_c6 (all_not_prime_cons fermat85_c7 (all_not_prime_cons fermat85_c8 (all_not_prime_nil)))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
