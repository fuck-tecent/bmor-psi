import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ContractDefs

/-! Basic identities for the three independent labels and translated means. -/

noncomputable section
open Finset
open scoped BigOperators
namespace Five.Contract

variable {A B X ι : Type}

theorem prod_mean [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 p, f p) = 𝔼 a, 𝔼 b, f (a,b) := by
  rw [← univ_product_univ, expect_product]

theorem tri_product [Fintype A] (f g h : A → ℝ) :
    (𝔼 p : Tri A, f p.1 * g p.2.1 * h p.2.2) =
      (𝔼 a, f a) * (𝔼 b, g b) * (𝔼 c, h c) := by
  simp_rw [prod_mean]
  simp_rw [mul_assoc, ← mul_expect, ← expect_mul]

theorem avg_root [Fintype A] {f g : A → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) :
    (𝔼 a, Real.sqrt (f a * g a)) ≤ Real.sqrt ((𝔼 a, f a) * (𝔼 a, g a)) := by
  apply Real.le_sqrt_of_sq_le
  have h := expect_mul_sq_le_sq_mul_sq univ
    (fun a => Real.sqrt (f a)) (fun a => Real.sqrt (g a))
  simp_rw [Real.sqrt_mul (hf _)]
  simpa only [Real.sq_sqrt (hf _), Real.sq_sqrt (hg _)] using h

section Shift
variable [AddCommGroup X] [Fintype X] [Fintype ι]

theorem mean_shift (f : X → ℝ) (t : X) :
    (𝔼 x, f (x-t)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.subRight t) _ _ (fun _ => rfl)

theorem mean_reflect (f : X → ℝ) (n t u : X) :
    (𝔼 x, f (n-x-t-u)) = 𝔼 x, f x :=
  Fintype.expect_equiv (((Equiv.subLeft n).trans
    (Equiv.subRight t)).trans (Equiv.subRight u)) _ _ (fun _ => rfl)

theorem left_shift (f : X → ℝ) (v : ι → X) (h : ι → ℝ) :
    (𝔼 t, 𝔼 a, f (t-v a) * h a) = (𝔼 x, f x) * (𝔼 a, h a) := by
  rw [expect_comm]
  simp_rw [← expect_mul, mean_shift, ← mul_expect]

theorem right_shift (f : X → ℝ) (v : ι → X) (h : ι → ℝ) (n : X) :
    (𝔼 t, 𝔼 b, 𝔼 c, f (n-t-v b-v c) * (h b * h c)) =
      (𝔼 x, f x) * ((𝔼 a, h a) * (𝔼 a, h a)) := by
  rw [expect_comm]
  conv_lhs =>
    enter [2, b]
    rw [expect_comm]
  simp_rw [← expect_mul, mean_reflect, ← mul_expect, ← expect_mul]

variable [Nonempty ι]

theorem mean_d2 (Z : X → ℝ) (v : ι → X) :
    (𝔼 t, d2 Z v t) = 𝔼 x, Z x := by
  simpa only [d2, mul_one, Fintype.expect_one] using left_shift Z v (fun _ => 1)

theorem mean_d3 (Z : X → ℝ) (v : ι → X) (n : X) :
    (𝔼 t, d3 Z v (n-t)) = 𝔼 x, Z x := by
  simpa only [d3, mul_one, Fintype.expect_one] using right_shift Z v (fun _ => 1) n

end Shift
end Five.Contract
