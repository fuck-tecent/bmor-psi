import Conjectures.LonelyRunner.SparseElevenBinaryGrid.Freq

/- The resonance argument adapts TwoSupportRelationComponents (b3ecfb09e)
   to arbitrary cyclic groups with pairwise separation on the difference box. -/
open Finset
namespace SGrid
noncomputable section
abbrev Resonance {p : ℕ} (v w y : ZMod p) :=
  {k : Frequency × Frequency × Frequency //
    (k.1.val : ZMod p) * v + (k.2.1.val : ZMod p) * w +
      (k.2.2.val : ZMod p) * y = 0}

private theorem resonance_projections {p : ℕ} {v w y : ZMod p}
    (hij : Sep v w)
    (hik : Sep v y)
    (hjk : Sep w y) :
    Function.Injective (fun a : Resonance v w y => a.val.1) ∧
    Function.Injective (fun a : Resonance v w y => a.val.2.1) ∧
    Function.Injective (fun a : Resonance v w y => a.val.2.2) := by
  have step (a b : Resonance v w y) :
      ((a.val.1.val - b.val.1.val : ℤ) : ZMod p) * v +
      ((a.val.2.1.val - b.val.2.1.val : ℤ) : ZMod p) * w +
      ((a.val.2.2.val - b.val.2.2.val : ℤ) : ZMod p) * y = 0 := by
    rw [Int.cast_sub, Int.cast_sub, Int.cast_sub, sub_mul, sub_mul, sub_mul]
    linear_combination a.property - b.property
  constructor
  · intro a b he
    have hs := step a b
    change a.val.1 = b.val.1 at he
    rw [he, sub_self, Int.cast_zero, zero_mul, zero_add] at hs
    obtain ⟨hx, hy⟩ := hjk
      (freq_sub_abs a.val.2.1 b.val.2.1) (freq_sub_abs a.val.2.2 b.val.2.2) hs
    exact Subtype.ext (Prod.ext he (Prod.ext (Subtype.ext (sub_eq_zero.mp hx))
      (Subtype.ext (sub_eq_zero.mp hy))))
  constructor
  · intro a b he
    have hs := step a b
    change a.val.2.1 = b.val.2.1 at he
    rw [he, sub_self, Int.cast_zero, zero_mul, add_zero] at hs
    obtain ⟨hx, hy⟩ := hik
      (freq_sub_abs a.val.1 b.val.1) (freq_sub_abs a.val.2.2 b.val.2.2) hs
    exact Subtype.ext (Prod.ext (Subtype.ext (sub_eq_zero.mp hx))
      (Prod.ext he (Subtype.ext (sub_eq_zero.mp hy))))
  · intro a b he
    have hs := step a b
    change a.val.2.2 = b.val.2.2 at he
    rw [he, sub_self, Int.cast_zero, zero_mul, add_zero] at hs
    obtain ⟨hx, hy⟩ := hij
      (freq_sub_abs a.val.1 b.val.1) (freq_sub_abs a.val.2.1 b.val.2.1) hs
    exact Subtype.ext (Prod.ext (Subtype.ext (sub_eq_zero.mp hx))
      (Prod.ext (Subtype.ext (sub_eq_zero.mp hy)) he))

private theorem triple_mean {p : ℕ} [NeZero p] (v w y : ZMod p)
    (c d e : Frequency → ℂ) :
    meanC (fun l => series v c l * series w d l * series y e l) =
      ∑ a : Resonance v w y, c a.val.1 * d a.val.2.1 * e a.val.2.2 := by
  classical
  let t (a : Frequency × Frequency × Frequency) : ZMod p :=
    (a.1.val : ZMod p) * v + (a.2.1.val : ZMod p) * w + (a.2.2.val : ZMod p) * y
  let f (a : Frequency × Frequency × Frequency) : ℂ := c a.1 * d a.2.1 * e a.2.2
  have heq (l : ZMod p) : series v c l * series w d l * series y e l =
      ∑ a : Frequency × Frequency × Frequency, f a * ZMod.stdAddChar (t a * l) := by
    rw [mul_assoc, series, series, series, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [f, t, mode, add_mul, AddChar.map_add_eq_mul]
    ac_rfl
  simp only [heq, mean_chars]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter (fun a => t a = 0))
    (p := fun a => t a = 0) (fun a => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f

private theorem sum_comp_le {A B : Type*} [Fintype A] [Fintype B]
    (g : A → B) (hg : Function.Injective g) (f : B → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ a, f (g a)) ≤ ∑ b, f b := by
  classical
  rw [← Finset.sum_image (hg.injOn)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hf b

private theorem cube_amgm {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x*y*z ≤ (x^3 + y^3 + z^3) / 3 := by
  have h : 0 ≤ (x + y + z) * ((x-y)^2 + (x-z)^2 + (y-z)^2) := by positivity
  nlinarith only [h]

theorem triple_bound {p : ℕ} [NeZero p] {v w y : ZMod p}
    (hij : Sep v w)
    (hik : Sep v y)
    (hjk : Sep w y)
    (c d e : Frequency → ℂ) (T : ℝ)
    (hc : (∑ a, ‖c a‖ ^ 3) ≤ T) (hd : (∑ a, ‖d a‖ ^ 3) ≤ T)
    (he : (∑ a, ‖e a‖ ^ 3) ≤ T) :
    (meanC (fun l => series v c l * series w d l * series y e l)).re ≤ T := by
  classical
  rw [triple_mean]
  let R := Resonance v w y
  obtain ⟨hi, hj, hk⟩ := resonance_projections hij hik hjk
  have h₁ := (sum_comp_le (fun a : R => a.val.1) hi (fun a => ‖c a‖ ^ 3)
    (fun a => by positivity)).trans hc
  have h₂ := (sum_comp_le (fun a : R => a.val.2.1) hj (fun a => ‖d a‖ ^ 3)
    (fun a => by positivity)).trans hd
  have h₃ := (sum_comp_le (fun a : R => a.val.2.2) hk (fun a => ‖e a‖ ^ 3)
    (fun a => by positivity)).trans he
  rw [Complex.re_sum]
  calc
    _ ≤ ∑ a : R, (‖c a.val.1‖ ^ 3 + ‖d a.val.2.1‖ ^ 3 + ‖e a.val.2.2‖ ^ 3) / 3 := by
      apply Finset.sum_le_sum
      intro a _
      apply (Complex.re_le_norm _).trans
      rw [norm_mul, norm_mul]
      exact cube_amgm (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    _ ≤ T := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib]
      linarith only [h₁, h₂, h₃]

end
end SGrid
