import Mathlib
open scoped Topology
namespace GouGaussianBounds
noncomputable section

theorem polynomial_gaussian_half (D y:ℝ) (hD:0≤D) :
    (1+|y|)^D*Real.exp (-y^2/2)≤Real.exp (D^2/2) := by
  have hy : 0<1+|y| := by positivity
  have hl : Real.log (1+|y|)≤|y| := by simpa using Real.log_le_sub_one_of_pos hy
  rw [Real.rpow_def_of_pos hy,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hm:=mul_le_mul_of_nonneg_right hl hD
  nlinarith [sq_nonneg (|y|-D),sq_abs y]

theorem logarithmic_power_bound (D ε:ℝ) (hD:0≤D) (hε:0<ε) :
    ∃ C:ℝ, 0<C ∧ ∀ q:ℝ, 1≤q → (1+Real.log (2*q))^D≤C*q^ε := by
  let δ : ℝ := ε/(D+1)
  have hδ : 0<δ := div_pos hε (by linarith)
  let A : ℝ := 1+Real.log 2+δ⁻¹
  have hl2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨A^D,Real.rpow_pos_of_pos hA _,?_⟩
  intro q hq
  have hq0 : 0<q := by linarith
  have hx : 0≤Real.log q := Real.log_nonneg hq
  have he1 : 1≤Real.exp (δ*Real.log q) := Real.one_le_exp (mul_nonneg hδ.le hx)
  have hxexp : Real.log q≤δ⁻¹*Real.exp (δ*Real.log q) := by
    have hh:=Real.add_one_le_exp (δ*Real.log q)
    rw [mul_comm (δ⁻¹), ← div_eq_mul_inv]
    apply (le_div_iff₀ hδ).mpr
    nlinarith
  have hb : 1+Real.log (2*q)≤A*Real.exp (δ*Real.log q) := by
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hq0.ne']
    have hh:=mul_le_mul_of_nonneg_left he1 (show 0≤1+Real.log 2 by linarith)
    dsimp [A]
    nlinarith
  have hδD : δ*D≤ε := by
    dsimp [δ]
    have he : ε/(D+1)*D=ε*D/(D+1) := by ring
    rw [he]
    apply (div_le_iff₀ (show 0<D+1 by linarith)).mpr
    nlinarith
  calc
    _ ≤ (A*Real.exp (δ*Real.log q))^D := Real.rpow_le_rpow
      (by have hh:=Real.log_nonneg (show 1≤2*q by linarith); linarith) hb hD
    _ = A^D*Real.exp (δ*Real.log q*D) := by
      rw [Real.mul_rpow hA.le (Real.exp_pos _).le,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    _ ≤ A^D*Real.exp (Real.log q*ε) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hA.le _)
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = _ := by rw [Real.rpow_def_of_pos hq0]


theorem tail_gaussian {q y:ℝ} (hq:3≤q) (hy:80*Real.log (2*q)≤|y|) :
    Real.exp (-y^2/2)≤q^(-11:ℝ) := by
  have hq0 : 0<q := by linarith
  have hx : 1≤Real.log q := by
    have hh : Real.exp 1≤q := Real.exp_one_lt_three.le.trans hq
    have hlog := Real.log_le_log (Real.exp_pos 1) hh
    simpa only [Real.log_exp] using hlog
  have hL : Real.log q≤Real.log (2*q) := Real.log_le_log hq0 (by linarith)
  have hy' : 80*Real.log q≤|y| := by linarith
  have hsq : 6400*(Real.log q)^2≤y^2 := by nlinarith [sq_abs y]
  rw [Real.rpow_def_of_pos hq0]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (Real.log q-1)]

end
end GouGaussianBounds
