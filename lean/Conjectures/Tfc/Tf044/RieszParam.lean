import Mathlib
import Conjectures.Tfc.Tf022Part01.RealBetaPrime
import Conjectures.Tfc.Tf000.KernelIntegrability

open MeasureTheory Set Filter Real TfcTf000
namespace TF44
noncomputable section

theorem paramRow {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B) :
    (∫ t : ℝ in Ioi 0, t^(a-1)*(A+t*B)^(-(a+b))) =
      ProbabilityTheory.beta a b * A^(-b)*B^(-a) := by
  let g := fun t : ℝ => t^(a-1)*(A+t*B)^(-(a+b))
  let d := A/B
  have hd : 0<d := div_pos hA hB
  have H := integral_comp_mul_left_Ioi' g 0 hd
  rw [mul_zero,smul_eq_mul] at H
  have he : (∫ t in Ioi 0, g (d*t)) =
      (d^(a-1)*A^(-(a+b)))*ProbabilityTheory.beta a b := by
    rw [←CriticalScale.beta_prime ha hb,←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0<t := ht
    have eq : A+d*t*B = A*(1+t) := by unfold d; field_simp
    dsimp only [g]
    rw [eq,mul_rpow hd.le ht'.le,mul_rpow hA.le (by positivity)]
    ring
  rw [←H,he,←mul_assoc,←mul_assoc,mul_comm d,← rpow_add_one hd.ne',sub_add_cancel]
  unfold d
  rw [div_rpow hA.le hB.le,div_eq_mul_inv,← rpow_neg hB.le,
    mul_right_comm (A^a),← rpow_add hA,show a + -(a+b) = -b by ring]
  ring

variable {N : ℕ}

def row (a b : ℝ) (x : Space N) (t : ℝ) (y : Space N) :=
  t^(a-1)*(‖x-y‖^2+t*‖y‖^2)^(-(a+b))

theorem rowMeas (a b : ℝ) (x : Space N) : Measurable (Function.uncurry (row a b x)) := by
  unfold Function.uncurry row
  fun_prop

theorem rowPos (a b : ℝ) (x : Space N) {t : ℝ} (ht : 0<t) (y : Space N) :
    0 ≤ row a b x t y := by unfold row; positivity

theorem rowShift (x y : Space N) {t : ℝ} (ht : 0<t) :
    ‖x-y‖^2+t*‖y‖^2 = (1+t)*(t/(1+t)^2*‖x‖^2 + ‖y-(1+t)⁻¹ • x‖^2) := by
  rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_right,real_inner_comm y x,
    norm_smul,Real.norm_of_nonneg (by positivity)]
  field_simp
  ring

theorem rowTime {α : ℝ} (hn : 1 ≤ N) (ha : 0<α) (hu : α<(N:ℝ)/2) (x : Space N) :
    (fun y => ∫ t : ℝ in Ioi 0, row ((N:ℝ)/4) (((N:ℝ)-α)/2) x t y) =ᵐ[volume]
      (fun y => ProbabilityTheory.beta ((N:ℝ)/4) (((N:ℝ)-α)/2) *
        (‖x-y‖^(α-(N:ℝ))*‖y‖^(-((N:ℝ)/2)))) := by
  have : NeZero N := ⟨by omega⟩
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  filter_upwards [(volume : Measure (Space N)).ae_ne x,
    (volume : Measure (Space N)).ae_ne 0] with y hy hy'
  have h1 := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
  have h2 := norm_pos_iff.mpr hy'
  dsimp only [row]
  rw [paramRow (by positivity) (by linarith) (by positivity) (by positivity),
    ← rpow_natCast_mul h1.le,← rpow_natCast_mul h2.le,Nat.cast_ofNat,
    show 2*(-(((N:ℝ)-α)/2)) = α-N by ring,show 2*(-((N:ℝ)/4)) = -(N/2) by ring,mul_assoc]

end
end TF44
