import Conjectures.Tfc.Tf022Part01.BubbleOrigin
open TfcTf000 SmallSetInteraction Real
namespace CriticalScale
noncomputable def bubbleScale (N : ℕ) (α : ℝ) :=
  (Real.Gamma (((N:ℝ)-α)/2)/((2:ℝ)^α*Real.Gamma (((N:ℝ)+α)/2)))^(-1/α)

theorem bubble_scale_unique {N : ℕ} (hn : 1≤N) {α A : ℝ} (ha : 0<α) (han : α<N)
    (hA : 0<A) (W : Profile N) (h0 : W 0=1)
    (hEq : W 0 = densityPotential N α (fun x => (W x)^(((N:ℝ)+α)/((N:ℝ)-α))) 0)
    (hshape : ∀ x, W x=(1+‖x‖^2/A^2)^(-((N:ℝ)-α)/2)) :
    A=bubbleScale N α := by
  let C := Real.Gamma (((N:ℝ)-α)/2)/((2:ℝ)^α*Real.Gamma (((N:ℝ)+α)/2))
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hc : 0<C := div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by linarith)))
  have he : (-((N:ℝ)-α)/2)*(((N:ℝ)+α)/((N:ℝ)-α)) = -((N:ℝ)+α)/2 := by
    field_simp [sub_ne_zero.mpr han.ne']
  have hf : (fun x => (W x)^(((N:ℝ)+α)/((N:ℝ)-α))) =
      fun x => (1+‖x‖^2/A^2)^(-((N:ℝ)+α)/2) := by
    funext x; rw [hshape,←Real.rpow_mul (by positivity : 0≤1+‖x‖^2/A^2),he]
  rw [h0,hf,bubble_origin hn ha han hA] at hEq
  change 1=A^α*C at hEq
  have hpow : A^α=C⁻¹ := (eq_inv_of_mul_eq_one_left hEq.symm)
  change A=C^(-1/α)
  rw [show -1/α=-(α⁻¹) by ring,Real.rpow_neg hc.le,←Real.inv_rpow hc.le,←hpow,
    Real.rpow_rpow_inv hA.le ha.ne']
end CriticalScale
