import Conjectures.Tfc.Tf044.Mult

open MeasureTheory
namespace TF44

variable {ν C : ℝ} {V v : ℝ→ℝ}

theorem shifted_eq (h:Dom ν V C v) :
    shifted ν V C v = (∫ ξ, kinetic ν v ξ)+(∫ x, (V x+C)*v x^2) := by
  have h0 := h.1.integrable_sq.const_mul C
  have hV : Integrable (fun x => V x*v x^2) volume := by
    apply (h.2.2.sub h0).congr
    filter_upwards with x
    simp only [Pi.sub_apply,add_mul,add_sub_cancel_right]
  unfold shifted form
  simp_rw [add_mul]
  rw [integral_add hV h0, integral_const_mul,add_assoc]

theorem shifted_le (hn:0<ν) (hv:∀ᵐ x ∂volume,1≤V x+C) (h:Dom ν V C v) :
    (∫ x,v x^2) ≤ shifted ν V C v ∧ (∫ ξ,kinetic ν v ξ) ≤ shifted ν V C v ∧
    (∫ x,(V x+C)*v x^2) ≤ shifted ν V C v := by
  have hk : 0 ≤ ∫ ξ,kinetic ν v ξ :=
    integral_nonneg fun x => mul_nonneg (mult_nonneg hn x) (sq_nonneg _)
  have hw : (∫ x,v x^2) ≤ ∫ x,(V x+C)*v x^2 := by
    apply integral_mono_ae h.1.integrable_sq h.2.2
    filter_upwards [hv] with x hx
    exact le_mul_of_one_le_left (sq_nonneg _) hx
  rw [shifted_eq h]
  exact ⟨hw.trans (le_add_of_nonneg_left hk),
    le_add_of_nonneg_right ((integral_nonneg fun x => sq_nonneg _).trans hw),le_add_of_nonneg_left hk⟩

end TF44
