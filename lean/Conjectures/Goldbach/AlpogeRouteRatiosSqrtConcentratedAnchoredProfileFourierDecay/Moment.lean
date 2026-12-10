import Mathlib

open MeasureTheory Set
namespace AnchoredDecay
noncomputable section

def X (N u : ℝ) := Real.exp u/N
def E (N p u : ℝ) := (X N u)^p * Real.exp (-(84*X N u))
def mass (p : ℝ) := Real.Gamma p / (84:ℝ)^p
theorem x_pos {N : ℝ} (hN : 0<N) (u : ℝ) : 0<X N u := div_pos (Real.exp_pos _) hN

theorem moment {N p : ℝ} (hN : 0<N) (hp : 0<p) :
    IntegrableOn (E N p) (Ioi 0) ∧ (∫ u in Ioi (0:ℝ), E N p u) ≤ mass p := by
  let g := fun x : ℝ => x^(p-1)*Real.exp (-(84*x))
  have hI : IntegrableOn g (Ioi 0) := by
    simpa [g,neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p:=(1:ℝ)) (s:=p-1) (b:=84) (by linarith) one_pos (by norm_num)
  let f := fun v : ℝ => Real.exp v • g (Real.exp v)
  have hF : Integrable f := (integrable_comp_exp g).mpr hI
  have he : E N p = fun u => f (u-Real.log N) := by
    funext u
    have hr : X N u = Real.exp (u-Real.log N) := by rw [Real.exp_sub,Real.exp_log hN];rfl
    simp only [E,hr,f,g,smul_eq_mul]
    have h := Real.rpow_add_one (Real.exp_pos (u-Real.log N)).ne' (p-1)
    rw [sub_add_cancel] at h
    rw [h];ring
  have hfull : Integrable (E N p) := he ▸ hF.comp_sub_right _
  refine ⟨hfull.integrableOn,?_⟩
  calc
    _ ≤ ∫ u, E N p u := setIntegral_le_integral hfull (.of_forall fun u => by unfold E; positivity [x_pos hN u])
    _ = ∫ u, f u := by rw [he,integral_sub_right_eq_self]
    _ = ∫ x in Ioi 0,g x := integral_comp_exp g
    _ = _ := by rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hp (by norm_num : (0:ℝ)<84)]; simp [mass,Real.inv_rpow (by norm_num : (0:ℝ)≤84),div_eq_mul_inv,mul_comm]

theorem step {p : ℝ} (hp : 0<p) : mass (p+1) = mass p*p/84 := by
  unfold mass
  rw [Real.Gamma_add_one hp.ne', Real.rpow_add_one (by norm_num : (84:ℝ) ≠ 0)]
  ring
theorem E_step {N : ℝ} (hN : 0<N) (p u : ℝ) : E N (p+1) u = E N p u*X N u := by
  unfold E
  rw [Real.rpow_add_one (x_pos hN u).ne'];ring
end
end AnchoredDecay
