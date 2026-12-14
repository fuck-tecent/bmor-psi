import Conjectures.Goldbach.Ogp05Divisor.DvSize
import Conjectures.Goldbach.Ogp05Divisor.DvResidue

open Finset Real Filter GaussianChen GaussDisk Dv05Aux
open scoped Classical
noncomputable section
namespace Dv05

open Dv05Aux.Sieve

lemma budget {X : ℕ} (hx : 2 ≤ (X:ℝ)) (hv : 1 ≤ V X) (hy : 2 ≤ y X)
    (hm : (∑ p ∈ P X, 1 / N p) ≤ 2 * V X)
    {s : Finset G} (hs : s ⊆ P X) {q : G} (hq : q ≠ 0)
    (hsize : N q ≤ (X:ℝ)^(1/8:ℝ)) :
    N q * major X s q ⌈V X⌉₊ * V X ≤ 360 * X := by
  have hm' := (sum_le_sum_of_subset_of_nonneg hs
    (f := fun p => 1 / N p) (fun p _ _ => div_nonneg zero_le_one (N_nn p))).trans hm
  have ht : N q * (2 * (π * X / N q) * exp ((∑ p ∈ s, 1 / N p)/25) / 2^⌈V X⌉₊) *
      V X ≤ 4 * (π * X) := by
    have hn := N_pos hq
    have he : N q * (2 * (π * X / N q) * exp ((∑ p ∈ s, 1 / N p)/25) / 2^⌈V X⌉₊) =
        2 * (π * X) * exp ((∑ p ∈ s, 1 / N p)/25) / 2^⌈V X⌉₊ := by field_simp
    rw [he,div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (decay hv hm') (by positivity : 0 ≤ π * X)]
  rw [major,mul_add,add_mul]
  linarith only [ht,edge_q hx hv hy hs hsize,
    mul_le_mul_of_nonneg_right pi_lt_four.le (by positivity : (0:ℝ) ≤ X)]

lemma normalize {X : ℕ} {f : G → ℂ} {c : ℂ} {E : ℝ} (hx' : 10000 ≤ X)
    (hv : 1 ≤ V X) (hf : ∀ z, ‖f z‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (he : ‖(∑ z ∈ disk X, f z) - (↑(π * X) : ℂ) * c‖ ≤ E)
    (hb : E * V X ≤ 360 * X) (hd : edge X ≤ E) :
    ‖(∑ w ∈ As05.S X, f (As05.Z w)) / ((As05.S X).card:ℂ) - c‖ ≤ 1080 / V X := by
  have hx : 2 ≤ (X:ℝ) := by exact_mod_cast (show 2 ≤ X by omega)
  have hS := As05.S_lower hx'
  have ha : 0 < ((As05.S X).card:ℝ) := by linarith
  have ha' : ((As05.S X).card:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [div_sub' ha', norm_div, Complex.norm_natCast, le_div_iff₀ (by linarith),
    div_mul_eq_mul_div, div_le_iff₀ ha]
  have h := transfer hx f c hf hc he
  have he' : 4 ≤ edge X := by unfold edge;linarith [sqrt_nonneg (X:ℝ)]
  have h' := h.trans (show E + edge X + 4 ≤ 3 * E by linarith)
  linarith only [mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ V X),hb,hS]

end Dv05
