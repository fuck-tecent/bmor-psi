import Mathlib

/- Weighted duplication for smooth's four-slot construction.
The resampling argument uses the involution from OAI.SquareDifference.expect_update,
OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68,
as reproduced in BloomMaynard2022SarkozyNoSquareDifferences.GaussSum. -/

namespace GBDiag.Oct
open Finset Function
open scoped BigOperators

theorem weighted_square {I : Type} [Fintype I] (A U B : I → ℝ)
    (h : ∀ i, |A i| ≤ U i) :
    (𝔼 i, A i * B i)^2 ≤ (𝔼 i, U i) * 𝔼 i, U i * (B i)^2 := by
  have hu (i : I) := (abs_nonneg _).trans (h i)
  have hs := sum_sq_le_sum_mul_sum_of_sq_le_mul (r := fun i => A i * B i)
    (f := U) (g := fun i => U i * B i ^ 2) univ
    (fun i _ => hu i) (fun i _ => mul_nonneg (hu i) (sq_nonneg _))
    (fun i _ => by
      rw [mul_pow, ← mul_assoc, ← pow_two]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((h i).trans (le_abs_self _)))
        (sq_nonneg _))
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card, div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right hs (sq_nonneg _)

namespace Dup

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [Nonempty G]

private theorem resample (u : I) (f : (I → G) → ℝ) :
    (𝔼 X, 𝔼 t, f (update X u t)) = 𝔼 X, f X := by
  let e : ((I → G) × G) ≃ ((I → G) × G) :=
    { toFun := fun a => (update a.1 u a.2, a.1 u)
      invFun := fun a => (update a.1 u a.2, a.1 u)
      left_inv := by rintro ⟨X, t⟩; simp
      right_inv := by rintro ⟨X, t⟩; simp }
  have h := Fintype.expect_equiv e
    (fun a : (I → G) × G => f (update a.1 u a.2))
    (fun a => f a.1) (fun _ => rfl)
  rw [← univ_product_univ, expect_product, expect_product] at h
  simpa only [expect_const univ_nonempty] using h

private theorem pair (u v : I) (huv : u ≠ v) (U B : (I → G) → ℝ)
    (hU : ∀ X t, U (update X u t) = U X)
    (hV : ∀ X t, U (update X v t) = U X)
    (hB : ∀ X t, B (update X v t) = B X) :
    (𝔼 X, U X * (𝔼 t, B (update X u t)) ^ 2) =
    𝔼 X, U X * B X * B (update X u (X v)) := by
  let F (X : I → G) := U X * B X * B (update X u (X v))
  have he : (𝔼 X, 𝔼 t, 𝔼 s, F (update (update X u t) v s)) = 𝔼 X, F X :=
    (resample u (fun X => 𝔼 s, F (update X v s))).trans (resample v F)
  refine Eq.trans ?_ he
  simp only [F, hV, hU, hB, update_self, update_comm huv.symm, update_idem,
    pow_two, Fintype.expect_mul_expect]
  simp only [mul_expect, mul_assoc]

theorem duplicate (u v : I) (huv : u ≠ v) (A U B : (I → G) → ℝ)
    (hA : ∀ X t, A (update X u t) = A X)
    (hU : ∀ X t, U (update X u t) = U X)
    (hV : ∀ X t, U (update X v t) = U X)
    (hB : ∀ X t, B (update X v t) = B X)
    (h : ∀ X, |A X| ≤ U X) {c : ℝ} (hc : (𝔼 X, U X) ≤ c) :
    (𝔼 X, A X * B X)^2 ≤ c * 𝔼 X, U X * B X * B (update X u (X v)) := by
  have he : (𝔼 X, A X * B X) = 𝔼 X, A X * 𝔼 t, B (update X u t) := by
    have ht := resample u (fun X => A X * B X)
    simpa only [hA, mul_expect] using ht.symm
  rw [he, ← pair u v huv U B hU hV hB]
  exact (weighted_square A U _ h).trans (mul_le_mul_of_nonneg_right hc
    (expect_nonneg fun X _ => mul_nonneg ((abs_nonneg _).trans (h X)) (sq_nonneg _)))

end Dup
end GBDiag.Oct
