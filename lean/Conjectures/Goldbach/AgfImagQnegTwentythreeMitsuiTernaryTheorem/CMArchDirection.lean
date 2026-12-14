import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMArchLogs
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMFejerBase

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField NumberField.Units
open scoped Classical
noncomputable section
namespace CMGold

def unitPhase (z : ℂ) : ℝ := z.arg / (2 * Real.pi)

theorem dirE_exp (t : ℝ) :
    circleE t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  rw [circleE, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]

theorem dirE_ne_zero (t : ℝ) : circleE t ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_circleE]; norm_num)

theorem dirE_one : circleE 1 = 1 := by
  rw [circleE, AddCircle.coe_period]
  simp

theorem dirE_neg (t : ℝ) : circleE (-t) = (circleE t)⁻¹ := by
  apply mul_left_cancel₀ (dirE_ne_zero t)
  rw [← circleE_add, add_neg_cancel, circleE_zero, mul_inv_cancel₀ (dirE_ne_zero t)]

theorem dirE_sub (s t : ℝ) : circleE (s - t) = circleE s / circleE t := by
  rw [sub_eq_add_neg, circleE_add, dirE_neg, div_eq_mul_inv]

theorem dirE_int_mul (n : ℤ) (t : ℝ) :
    circleE (n * t) = circleE t ^ n := by
  rw [← zsmul_eq_mul, circleE, circleE, AddCircle.coe_zsmul,
    AddCircle.toCircle_zsmul, Circle.coe_zpow]

theorem dirE_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    circleE (∑ i ∈ s, f i) = ∏ i ∈ s, circleE (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [circleE_zero]
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, circleE_add, ih]

theorem dirE_unitPhase (z : ℂ) :
    (‖z‖ : ℂ) * circleE (unitPhase z) = z := by
  rw [dirE_exp, unitPhase, mul_div_cancel₀ _ Real.two_pi_pos.ne',
    Complex.norm_mul_exp_arg_mul_I]

theorem unitPhase_abs_le (z : ℂ) : |unitPhase z| ≤ 1 := by
  rw [unitPhase, abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
  linarith only [Complex.abs_arg_le_pi z, Real.pi_pos]

theorem dirE_unitPhase_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    circleE (unitPhase (z * w)) = circleE (unitPhase z) * circleE (unitPhase w) := by
  apply mul_left_cancel₀ (a := (‖z * w‖ : ℂ))
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (mul_ne_zero hz hw)))
  rw [dirE_unitPhase, norm_mul, Complex.ofReal_mul, mul_mul_mul_comm,
    dirE_unitPhase, dirE_unitPhase]

variable {K : Type} [Field K] [NumberField K]

def phaseLin (t : Fin (NumberField.Units.rank K) → ℝ) (v : InfinitePlace K) : ℝ :=
  ∑ i, t i * unitPhase (emb (fundSystem K i : 𝓞 K) v)

def archPoint (s : DIdx K → ℝ) : Arch K := fun v =>
  (Real.exp (logLin (fun i => s (Sum.inl i)) v) : ℂ) *
    circleE (s (Sum.inr v) + phaseLin (fun i => s (Sum.inl i)) v)

def archDir (x : Arch K) : DIdx K → ℝ :=
  Sum.elim (logCoord x) (fun v => unitPhase (x v) - phaseLin (logCoord x) v)

theorem phaseLin_add (s t : Fin (NumberField.Units.rank K) → ℝ) (v : InfinitePlace K) :
    phaseLin (s + t) v = phaseLin s v + phaseLin t v := by
  simp only [phaseLin, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem logLin_add (s t : Fin (NumberField.Units.rank K) → ℝ) (v : InfinitePlace K) :
    logLin (s + t) v = logLin s v + logLin t v := by
  simp only [logLin, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem norm_archPoint (s : DIdx K → ℝ) (v : InfinitePlace K) :
    ‖archPoint s v‖ = Real.exp (logLin (fun i => s (Sum.inl i)) v) := by
  rw [archPoint, norm_mul, norm_circleE, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

theorem archPoint_ne_zero (s : DIdx K → ℝ) (v : InfinitePlace K) : archPoint s v ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_archPoint]; exact (Real.exp_pos _).ne')

theorem archPoint_add (s t : DIdx K → ℝ) :
    archPoint (s + t) = archPoint s * archPoint t := by
  funext v
  let f (x : DIdx K → ℝ) := fun i : Fin (NumberField.Units.rank K) => x (Sum.inl i)
  have h : f (s + t) = f s + f t := rfl
  change (Real.exp (logLin (f (s + t)) v) : ℂ) *
    circleE ((s (Sum.inr v) + t (Sum.inr v)) + phaseLin (f (s+t)) v) = _
  rw [h, logLin_add, Real.exp_add, Complex.ofReal_mul, phaseLin_add, add_add_add_comm,
    circleE_add, mul_mul_mul_comm]
  rfl

theorem archPoint_basis_unit (j : Fin (NumberField.Units.rank K)) :
    archPoint (Pi.single (Sum.inl j) 1 : DIdx K → ℝ) = emb (fundSystem K j : 𝓞 K) := by
  funext v
  simp [archPoint, logLin, phaseLin, Pi.single_apply, ite_mul,
    Real.exp_log (norm_pos_iff.mpr (arch_emb_unit_ne_zero (fundSystem K j) v)),
    dirE_unitPhase]

theorem archPoint_basis_phase (w : InfinitePlace K) :
    archPoint (Pi.single (Sum.inr w) 1 : DIdx K → ℝ) = 1 := by
  funext v
  by_cases h : v = w <;>
    simp [archPoint, logLin, phaseLin, h, circleE_zero, dirE_one]

theorem archDir_smul {x : Arch K} (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r) :
    archDir (r • x) = archDir x := by
  simp only [archDir, logCoord_smul hx hr, Pi.smul_apply, Complex.real_smul,
    unitPhase, Complex.arg_real_mul _ hr]

theorem dirE_archDir_mul {x y : Arch K} (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0)
    (i : DIdx K) :
    circleE (archDir (x * y) i) = circleE (archDir x i) * circleE (archDir y i) := by
  cases i with
  | inl j => simp [archDir, logCoord_mul hx hy, circleE_add]
  | inr v =>
    simp only [archDir, Sum.elim_inr, Pi.mul_apply, logCoord_mul hx hy, phaseLin_add,
      dirE_sub, dirE_unitPhase_mul (hx v) (hy v), circleE_add]
    ring

theorem dirWave_mul (m : DIdx K → ℤ) {x y : Arch K} (hx : ∀ v, x v ≠ 0)
    (hy : ∀ v, y v ≠ 0) :
    fourierWave m (archDir (x * y)) = fourierWave m (archDir x) * fourierWave m (archDir y) := by
  simp only [fourierWave, dirE_sum, dirE_int_mul, dirE_archDir_mul hx hy,
    mul_zpow, Finset.prod_mul_distrib]

variable [IsTotallyComplex K]

theorem archDir_fund (j : Fin (NumberField.Units.rank K)) :
    archDir (emb (fundSystem K j : 𝓞 K)) = Pi.single (Sum.inl j) 1 := by
  funext i
  cases i with
  | inl i => simp [archDir, logCoord_fund, Pi.single_apply, eq_comm]
  | inr v => simp [archDir, phaseLin, logCoord_fund, ite_mul]

theorem meanLog_archPoint (s : DIdx K → ℝ) : meanLog (archPoint s) = 0 := by
  simp only [meanLog, norm_archPoint, Real.log_exp, sum_logLin, zero_div]

theorem archRadius_archPoint (s : DIdx K → ℝ) : archRadius (archPoint s) = 1 := by
  rw [archRadius, ite_eq_left (archPoint_ne_zero s), meanLog_archPoint, Real.exp_zero]

theorem archPoint_archDir {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    archPoint (archDir x) = Real.exp (-meanLog x) • x := by
  funext v
  simp only [archPoint, archDir, Sum.elim_inl, Sum.elim_inr, sub_add_cancel,
    logLin_logCoord, Pi.smul_apply, Complex.real_smul]
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (norm_pos_iff.mpr (hx v)), Complex.ofReal_mul,
    mul_comm (‖x v‖ : ℂ), mul_assoc, dirE_unitPhase]

end CMGold
end
