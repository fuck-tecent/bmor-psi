import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat75 : List (ℕ × ℕ) := [
  (1838, 1224), (1996, 1288), (2016, 800), (2027, 1680), (2111, 2232), (2153, 2196),
  (2174, 1008), (2352, 624)
]

private lemma fermat75_c0 : checkFermat 1838 1224 = true := by
  decide +kernel

private lemma fermat75_c1 : checkFermat 1996 1288 = true := by
  decide +kernel

private lemma fermat75_c2 : checkFermat 2016 800 = true := by
  decide +kernel

private lemma fermat75_c3 : checkFermat 2027 1680 = true := by
  decide +kernel

private lemma fermat75_c4 : checkFermat 2111 2232 = true := by
  decide +kernel

private lemma fermat75_c5 : checkFermat 2153 2196 = true := by
  decide +kernel

private lemma fermat75_c6 : checkFermat 2174 1008 = true := by
  decide +kernel

private lemma fermat75_c7 : checkFermat 2352 624 = true := by
  decide +kernel

lemma fermat75_not_prime :
    ∀ t ∈ fermat75, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat75_c0 (all_not_prime_cons fermat75_c1 (all_not_prime_cons fermat75_c2 (all_not_prime_cons fermat75_c3 (all_not_prime_cons fermat75_c4 (all_not_prime_cons fermat75_c5 (all_not_prime_cons fermat75_c6 (all_not_prime_cons fermat75_c7 (all_not_prime_nil))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
