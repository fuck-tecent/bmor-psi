import Conjectures.Goldbach.Ogp12SieveShift.SsLocal

namespace Conjectures.Goldbach.Ogp12SieveEven_aux

open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
noncomputable section

lemma seG_est {c : ℤ} {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p)
    (hcop : (ssRes c p).Coprime p) : |ssG c p - 1/(p:ℝ)| ≤ 16/(p:ℝ)^2 := by
  rw [ssG, ite_eq_right (show p ≠ 2 by omega), show 16/(p:ℝ)^2 = 16 * (1/(p:ℝ)^2) by ring]
  exact law_prime hp h11 hcop

lemma seG_zero {c : ℤ} {p : ℕ} (hcop : ¬ (ssRes c p).Coprime p) :
    ssG c p = 0 := by
  simp [ssG, law, density, hcop]

end
end Conjectures.Goldbach.Ogp12SieveEven_aux
