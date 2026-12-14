import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.MomentDefs
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.ShiftVdc
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.AverageCS

/- A weighted Cauchy step along x + a(t) = constant.
The finite ambient set in the new variable contains both the old x-support and
the image of the rectangle. Only the left weight is restricted to the old support. -/
namespace GBDiag.Moment
open Finset
open scoped BigOperators
noncomputable section

structure Trial (K x b c : ℝ) : Prop where
  hb : 0 ≤ b
  hc : 0 ≤ c
  sq : x ^ 2 ≤ K * b * c

namespace Trial
variable {ι : Type} {K x b c : ℝ}

theorem null (K : ℝ) : Trial K 0 0 0 := by
  constructor <;> simp

theorem addAll {S : Finset ι} {a b c : ι → ℝ} (hK : 0 ≤ K)
    (h : ∀ i ∈ S, Trial K (a i) (b i) (c i)) :
    Trial K (∑ i ∈ S, a i) (∑ i ∈ S, b i) (∑ i ∈ S, c i) := by
  refine ⟨sum_nonneg (fun i hi => (h i hi).hb), sum_nonneg (fun i hi => (h i hi).hc), ?_⟩
  rw [mul_sum _ _ K]
  exact sum_cs_of_pointwise S a (fun i => K * b i) c
    (fun i hi => mul_nonneg hK (h i hi).hb) (fun i hi => (h i hi).hc)
    (fun i hi => (h i hi).sq)

theorem div (h : Trial K x b c) {t : ℝ} (ht : 0 ≤ t) :
    Trial K (x / t) (b / t) (c / t) := by
  refine ⟨div_nonneg h.hb ht, div_nonneg h.hc ht, ?_⟩
  rw [div_pow, ← mul_div_assoc K b t, div_mul_div_comm, ← pow_two t]
  exact div_le_div_of_nonneg_right h.sq (sq_nonneg _)

theorem avg {S : Finset ι} {a b c : ι → ℝ} (hK : 0 ≤ K)
    (h : ∀ i ∈ S, Trial K (a i) (b i) (c i)) :
    Trial K (𝔼 i ∈ S, a i) (𝔼 i ∈ S, b i) (𝔼 i ∈ S, c i) := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, expect_eq_sum_div_card]
  exact (addAll hK h).div (by positivity)

end Trial

private def sheared (X J : Finset ℤ) (a : ℤ → ℤ) : Finset ℤ :=
  X ∪ (X ×ˢ J).image fun p => p.1 + a p.2

private theorem shear_sum (X J : Finset ℤ) (a : ℤ → ℤ) (G : ℤ → ℤ → ℝ)
    (hg : ∀ x ∉ X, ∀ t, G x t = 0) :
    (∑ u ∈ sheared X J a, 𝔼 t ∈ J, G (u - a t) t) =
      ∑ x ∈ X, 𝔼 t ∈ J, G x t := by
  rw [← expect_sum_comm, ← expect_sum_comm]
  refine expect_congr rfl fun t ht => ?_
  have hs : X.image (fun x => x + a t) ⊆ sheared X J a := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    exact mem_union_right _ (mem_image.mpr ⟨(x,t), mem_product.mpr ⟨hx, ht⟩, rfl⟩)
  have hz : ∀ u ∈ sheared X J a, u ∉ X.image (fun x => x + a t) → G (u - a t) t = 0 := by
    intro u _ hu
    exact hg _ (fun h => hu (mem_image.mpr ⟨_, h, sub_add_cancel _ _⟩)) t
  rw [← sum_subset hs hz, sum_image (fun _ _ _ _ he => add_right_cancel he)]
  simp only [add_sub_cancel_right]

private theorem shear_eq (X J : Finset ℤ) (a : ℤ → ℤ) (F : ℤ → ℝ)
    (G : ℤ → ℤ → ℝ) (hg : ∀ x ∉ X, ∀ t, G x t = 0) :
    (∑ u ∈ sheared X J a, F u * (𝔼 t ∈ J, G (u - a t) t)) =
      ∑ x ∈ X, 𝔼 t ∈ J, F (x + a t) * G x t := by
  have e := shear_sum X J a (fun x t => F (x + a t) * G x t)
    (by intro x hx t; simp only [hg x hx, mul_zero])
  simp only [sub_add_cancel] at e
  simp_rw [mul_expect]
  exact e

private theorem shear_pair (X J S : Finset ℤ) (a z : ℤ → ℤ) (M : ℤ → ℝ)
    (G : ℤ → ℤ → ℝ) (hg : ∀ x ∉ X, ∀ t, G x t = 0) :
    (∑ u ∈ sheared X J a, M u * (𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 t ∈ J,
      G (u - a t) t * G (u - a (t + (z j - z i))) (t + (z j - z i)))) =
      𝔼 i ∈ S, 𝔼 j ∈ S, ∑ x ∈ X, 𝔼 t ∈ J, M (x + a t) *
        (G x t * G (x + a t - a (t + (z j - z i))) (t + (z j - z i))) := by
  simp_rw [mul_expect]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun i _ => ?_
  rw [← expect_sum_comm]
  refine expect_congr rfl fun j _ => ?_
  have e := shear_eq X J a M
    (fun x t => G x t * G (x + a t - a (t + (z j - z i))) (t + (z j - z i)))
    (by intro x hx t; simp only [hg x hx, zero_mul])
  simpa only [mul_expect, sub_add_cancel] using e

theorem shift {H T : ℕ} (S : Finset ℤ) (hS : S.Nonempty) (a z : ℤ → ℤ)
    (hz : ∀ i ∈ S, 0 ≤ z i ∧ z i ≤ (T : ℤ)) (F M : ℤ → ℝ)
    (G : ℤ → ℤ → ℝ) {C : ℝ} (hF : ∀ u ∉ seg H, F u = 0)
    (hM : ∀ u, 0 ≤ M u) (hb : ∀ u, |F u| ≤ C * M u)
    (hg : ∀ x ∉ seg H, ∀ t, G x t = 0) (ht : ∀ t ∉ boxT T, ∀ x, G x t = 0) :
    Trial (2 * C ^ 2)
      (𝔼 x ∈ seg H, 𝔼 t ∈ boxT T, F (x + a t) * G x t)
      (𝔼 u ∈ seg H, M u)
      (𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 x ∈ seg H, 𝔼 t ∈ boxT T, M (x + a t) *
        (G x t * G (x + a t - a (t + (z j - z i))) (t + (z j - z i)))) := by
  let U := sheared (seg H) (boxT T) a
  let M₀ : ℤ → ℝ := fun u => if u ∈ seg H then M u else 0
  let B := fun (u t : ℤ) => G (u - a t) t
  let Q := fun u => 𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 t ∈ boxT T, B u t * B u (t + (z j - z i))
  have h1 : ∀ u ∈ U, Trial (2 * C ^ 2) (F u * (𝔼 t ∈ boxT T, B u t)) (M₀ u) (M u * Q u) := by
    intro u _
    have hv : (𝔼 t ∈ boxT T, B u t)^2 ≤ 2 * Q u :=
      shift_vdc S hS z hz (B u) (fun t h => ht t h _)
    have hq : 0 ≤ Q u := by linarith [sq_nonneg (𝔼 t ∈ boxT T, B u t)]
    refine ⟨by unfold M₀; split; exact hM _; exact le_rfl, mul_nonneg (hM _) hq, ?_⟩
    by_cases hu : u ∈ seg H
    · have he : (F u)^2 ≤ (C * M u)^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (F u)) (hb u) 2
      rw [mul_pow]
      unfold M₀
      rw [ite_eq_left hu]
      exact (mul_le_mul he hv (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
    · simp only [M₀, ite_eq_right hu, hF u hu, zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, le_refl]
  have hsum := (Trial.addAll (by positivity) h1).div (t := ((seg H).card : ℝ)) (by positivity)
  have hm : ∑ u ∈ U, M₀ u = ∑ u ∈ seg H, M u := by
    rw [← sum_subset (show seg H ⊆ U from subset_union_left)
      (show ∀ u ∈ U, u ∉ seg H → M₀ u = 0 from fun _ _ hu => ite_eq_right hu)]
    exact sum_congr rfl fun _ hu => ite_eq_left hu
  rw [hm] at hsum
  unfold U Q B at hsum
  rw [shear_eq _ _ _ _ _ hg, shear_pair _ _ _ _ _ _ _ hg] at hsum
  simp only [expect_eq_sum_div_card (s := seg H), ← expect_div]
  exact hsum

end
end GBDiag.Moment
