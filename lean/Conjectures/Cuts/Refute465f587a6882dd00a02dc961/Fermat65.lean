import Conjectures.Cuts.Refute465f587a6882dd00a02dc961.Core

namespace Conjectures.Cuts.Refute465f587a6882dd00a02dc961

def fermat65 : List (ℕ × ℕ) := [
  (1868, 1426), (1975, 2640), (2000, 1360), (2148, 720), (2247, 1200), (2297, 1920),
  (2312, 960), (2358, 784)
]

private lemma fermat65_c0 : checkFermat 1868 1426 = true := by
  decide +kernel

private lemma fermat65_c1 : checkFermat 1975 2640 = true := by
  decide +kernel

private lemma fermat65_c2 : checkFermat 2000 1360 = true := by
  decide +kernel

private lemma fermat65_c3 : checkFermat 2148 720 = true := by
  decide +kernel

private lemma fermat65_c4 : checkFermat 2247 1200 = true := by
  decide +kernel

private lemma fermat65_c5 : checkFermat 2297 1920 = true := by
  decide +kernel

private lemma fermat65_c6 : checkFermat 2312 960 = true := by
  decide +kernel

private lemma fermat65_c7 : checkFermat 2358 784 = true := by
  decide +kernel

lemma fermat65_not_prime :
    ∀ t ∈ fermat65, ¬ Nat.Prime ((t.1 + 1) ^ t.2 + t.1) :=
  all_not_prime_cons fermat65_c0 (all_not_prime_cons fermat65_c1 (all_not_prime_cons fermat65_c2 (all_not_prime_cons fermat65_c3 (all_not_prime_cons fermat65_c4 (all_not_prime_cons fermat65_c5 (all_not_prime_cons fermat65_c6 (all_not_prime_cons fermat65_c7 (all_not_prime_nil))))))))

end Conjectures.Cuts.Refute465f587a6882dd00a02dc961
