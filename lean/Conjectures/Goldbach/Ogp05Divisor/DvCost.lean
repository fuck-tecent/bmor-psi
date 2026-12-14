import Conjectures.Goldbach.Ogp05Divisor.DvLimit
import Conjectures.Goldbach.Ogp05Divisor.DvSOsc

open Finset Real Filter GaussianChen GaussDisk Dv05Aux
open scoped Classical
noncomputable section
namespace Dv05

lemma mask_error {a b : ℝ} {u v : ℂ} (ha : |a| ≤ 1) (hv : ‖v‖ = 1) :
    ‖(a:ℂ)*u - (b:ℂ)*v‖ ≤ ‖u-v‖ + |a-b| := by
  rw [show (a:ℂ)*u - (b:ℂ)*v = (a:ℂ)*(u-v) + (↑(a-b):ℂ)*v by push_cast;ring]
  have ha' : ‖(a:ℂ)‖ ≤ 1 := by simpa using ha
  refine (norm_add_le_of_le (norm_mul_le_of_le ha' le_rfl)
    (norm_mul_le_of_le le_rfl hv.le)).trans_eq ?_
  rw [one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma oscillation :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ,
      ‖chi X t - weighted X ⌈V X⌉₊ t‖ ≤ A * |t| * log (V X) + B / V X := by
  obtain ⟨A,ha,h⟩ := osc_cost
  obtain ⟨B,hb,h'⟩ := mask_cost
  refine ⟨A,B,ha,hb,?_⟩
  filter_upwards [h,eventually_ge_atTop 10000,p_v_lim.eventually
    (eventually_ge_atTop 2)] with X ho hx hv t
  have hle := Nat.le_ceil (V X)
  have hk : 2 ≤ ⌈V X⌉₊ := by exact_mod_cast hv.trans hle
  have hp : 0 < V X := by linarith
  have hS := count_pos hx
  have H (w : ℤ × ℤ) : |good (As05.Z w)| ≤ 1 := by unfold good; split <;> norm_num
  have H' (w : ℤ × ℤ) : ‖osc X ⌈V X⌉₊ t (As05.Z w)‖ = 1 := Sieve.norm_phase _
  rw [chi,weighted, ← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀ hS]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun w _ => mask_error (H w) (H' w))).trans ?_)
  rw [sum_add_distrib]
  refine (add_le_add (ho t) (h' _ _ hx hk)).trans ?_
  rw [add_mul]
  exact add_le_add (by apply le_of_eq;ring)
    ((div_le_div_of_nonneg_left (by positivity) hp hle).trans_eq (by ring))

end Dv05
