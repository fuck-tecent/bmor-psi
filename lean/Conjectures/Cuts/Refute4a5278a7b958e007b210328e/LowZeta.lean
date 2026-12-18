import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Defs
import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.RiemannZeta.AsymptoticsAndMeansPart1

namespace Shift18

open AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries

/-- The low-height truncation estimate on fixed proportional subintervals. -/
theorem zeta_approx (d : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (z : ℂ), 1 ≤ K → 1 ≤ z.re →
      d*K ≤ z.re → z.re ≤ 2*K → |z.im| ≤ 1/8 →
      ‖F K z - Z z‖ ≤ C * (K:ℝ) ^ (-(3:ℝ)/8) := by
  obtain ⟨B, hB, bound⟩ := riemannZeta_approx_dirichletPoly_sub_bound
    (c := 2) (by norm_num) (by linarith [Real.pi_gt_three])
  refine ⟨1/d+B, by positivity, fun K z hK hreal hlow hhigh him ↦ ?_⟩
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hkpos : (0:ℝ) < K := by linarith
  have hzpos : 0 < z.re := by linarith
  let σ : ℝ := 1/2-z.im
  have hσ : 0 < σ := by dsimp [σ]; linarith [(abs_le.mp him).2]
  have hz : (1:ℂ)/2+Complex.I*z = (σ:ℂ)+(z.re:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [σ]; ring
  have hf : F K z = dirichletPoly (fun _ ↦ 1) K ((σ:ℂ)+(z.re:ℂ)*Complex.I) := by
    simp only [F, dirichletPoly, one_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← hz]
    congr 1
    ring
  have hb := bound hK (σ := σ) (t := z.re) hσ
    (by rwa [abs_of_pos hzpos]) (by rwa [abs_of_pos hzpos])
  rw [abs_of_pos hzpos] at hb
  have hs : -σ ≤ -(3:ℝ)/8 := by dsimp [σ]; linarith [(abs_le.mp him).2]
  have hp : (K:ℝ)^(-σ) ≤ (K:ℝ)^(-(3:ℝ)/8) := Real.rpow_le_rpow_of_exponent_le hk hs
  have he : (K:ℝ)^(1-σ) = (K:ℝ)^(-σ) * K := by
    rw [show 1-σ = -σ+1 by ring, Real.rpow_add hkpos, Real.rpow_one]
  have hratio : (K:ℝ) / z.re ≤ 1/d := by
    apply (div_le_iff₀ hzpos).2
    rw [div_mul_eq_mul_div, one_mul]
    exact (le_div_iff₀ hd).2 (by simpa [mul_comm] using hlow)
  rw [Z, hf, hz, norm_sub_rev]
  calc
    _ ≤ (K:ℝ)^(1-σ)/z.re + B*(K:ℝ)^(-σ) := hb
    _ = (K:ℝ)^(-σ)*((K:ℝ)/z.re) + B*(K:ℝ)^(-σ) := by rw [he, mul_div_assoc]
    _ ≤ (K:ℝ)^(-(3:ℝ)/8)*(1/d) + B*(K:ℝ)^(-(3:ℝ)/8) := by gcongr
    _ = _ := by ring

private theorem gammaReal_exp {G : ℂ → ℂ} (hG : SM23.IsLogGamma G)
    {s : ℂ} (hs : 0 < s.re) :
    Complex.Gammaℝ s = Complex.exp (-(Real.log Real.pi:ℂ) * s/2 + G (s/2)) := by
  have hs' : 0 < (s/2).re := by simpa using half_pos hs
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [Complex.Gammaℝ_def, Complex.exp_add, (hG.2 _ hs').2,
    Complex.cpow_def_of_ne_zero hπ, Complex.ofReal_log Real.pi_pos.le]
  congr 2
  ring

/-- The functional equation written in terms of the holomorphic Hardy phase. -/
theorem zeta_reflect {G : ℂ → ℂ} (hG : SM23.IsLogGamma G) {z : ℂ}
    (hz : 0 < z.re) (hi : |z.im| < 1/2) :
    star (Z (star z)) = Complex.exp (2*Complex.I*SM23.th G z) * Z z := by
  let s : ℂ := 1/2 + Complex.I*z
  have hleft : star (Z (star z)) = riemannZeta (1-s) := by
    change (starRingEnd ℂ) (riemannZeta (1/2+Complex.I*(starRingEnd ℂ) z)) = _
    rw [
      ← riemannZeta_conj]
    congr 1
    apply Complex.ext <;> simp [s, Complex.conj_ofNat]; ring
  have hre : 0 < s.re := by simp [s]; linarith [(abs_lt.mp hi).2]
  have hre' : 0 < (1-s).re := by simp [s]; linarith [(abs_lt.mp hi).1]
  have him : (1-s).im ≠ 0 := by simp [s]; linarith
  rw [hleft, riemannZeta_dualGamma_functional_equation him,
    riemannDualGamma_eq_ratio him, sub_sub_cancel, gammaReal_exp hG hre,
    gammaReal_exp hG hre', ← Complex.exp_sub]
  congr 2
  have hp : s/2 = 1/4+Complex.I*z/2 := by dsimp [s]; ring
  have hm : (1-s)/2 = 1/4-Complex.I*z/2 := by dsimp [s]; ring
  rw [SM23.th, ← hp, ← hm]
  field_simp [Complex.I_ne_zero]
  ring

end Shift18
