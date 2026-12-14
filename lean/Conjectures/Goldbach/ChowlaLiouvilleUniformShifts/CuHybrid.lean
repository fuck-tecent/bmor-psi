import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuWave
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuHybridKernel
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuHLS
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuSpot

/-! Hybrid character estimate with a single exceptional interval.
Use Anorm_le_four from Goldbach-Proofs, ChowlaTypicalLiouvilleCancellation.lean,
for unrestricted frequencies. -/
open Finset ArithmeticFunction ChowlaMajor
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace CU.MA

theorem hybrid (hGRH : GoldbachQuasiRh.q7f (1/2:ℝ))
    {ε A0 C_beta D A1 : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hA : 1 ≤ A0)
    (hCb : 0 ≤ C_beta) (hD : 1 ≤ D) (hA1 : 1 ≤ A1) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H:ℝ)
    ∀ (h q s M N Z : ℕ), h ∣ H → 1 ≤ h → 1 ≤ q → (q:ℝ) ≤ L^A0 → s ∣ q →
    1 ≤ M → 1 ≤ N → Real.exp (L/100) ≤ (M:ℝ) → M*N ≤ 2*H →
    8 ≤ Z → (Z:ℝ) ≤ Real.exp (L ^ (1/2 - ε/16)) →
    ∀ (P : GoldbachQuasiRh.PrimePoolData k), (∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/p) →
    (1/8:ℝ) ≤ P.V ⟨0,hk⟩ → (∃ j₀, P.pool ⟨0,hk⟩ = ChowlaPoolTypeI.poolH ε H j₀) →
    (∀ i, ∀ p ∈ P.pool i, p.Coprime (q*H) ∧ Real.exp (L^(ε/8)) < (p:ℝ) ∧ p ≤ H) →
    ∀ (β : ℕ → ℂ) (j a : ℤ) (ω R : ℝ), (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ L^C_beta) →
    |ω| ≤ 2*L^A0 → 1 ≤ R → R ≤ (H:ℝ) → (M:ℝ)*N ≤ 2 * R * ((s*h:ℕ):ℝ) →
    let F := fun t => BChar P h (s*h) M N Z j q a ω t β
    (∀ T : ℝ, R ≤ T → on F T ≤ L^(2*C_beta+10)*T/((M:ℝ)*N)) ∧
    on F (R * L^A1) ≤ L^(-D)*R/((M:ℝ)*N) := by
  obtain ⟨E,hE,hspot⟩ := spot hε hε' hA
    (show 1 ≤ D+A1+2*C_beta+20 by linarith) hk
  filter_upwards [hspot, Hybrid.kernel hGRH hε hε' hA hCb hD hA1 hE]
    with H hpt hker L h q s M N Z hd hh hq hqL hs hM hN hM' hMN hZ hZ'
      P hV hV₀ hpool hcop β j a ω R hβ hω hR hRH hsize F
  have : NeZero q := ⟨by omega⟩
  have : NeZero (s*h) := ⟨(Nat.mul_pos (Nat.pos_of_dvd_of_pos hs hq) hh).ne'⟩
  obtain ⟨Bad,hcard,hgood⟩ := hpt q (s*h) (Nat.mul_dvd_mul hs hd) hqL P hV hV₀ hpool hcop
  let A := fun χ t => ‖Anorm P (∏ i : Fin k, P.V i) j q a ω (s*h) χ t‖^2
  refine hker h q s M N Z hd hh hq hqL hs hM hN hM' hMN hZ hZ' β R hβ hR hRH hsize
    A (hls_A_continuous P j q a ω (s*h)) ?_ Bad hcard ?_
  · intro χ t
    exact (pow_le_pow_left₀ (norm_nonneg _) (Anorm_le_four P hV j q a ω (s*h) χ t) 2).trans_eq
      (by norm_num)
  · exact fun χ t => hgood j a ω t χ hω

end CU.MA
end
