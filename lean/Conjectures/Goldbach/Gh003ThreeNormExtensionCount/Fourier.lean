import Conjectures.Goldbach.Gh003ThreeNormExtensionCount.Weights

namespace GHThree
noncomputable section
open Finset
open scoped Classical

variable {F : Type} [Field F] {d : ℕ} {ζ : ℂ} (χ : F →* ℂ)

lemma orthogonal (hd : 2 ≤ d) (hζ : IsPrimitiveRoot ζ d) (h0 : χ 0 = 0)
    (hp : ∀ x : F, x ≠ 0 → χ x ^ d = 1) (r : ℕ) (a : F) :
    (∑ i ∈ range d, wt χ i a * (ζ ^ (r*i))⁻¹) =
      if χ a = ζ^r then (d : ℂ) else 0 := by
  have hn := pow_ne_zero r (hζ.ne_zero (by omega))
  by_cases ha : a = 0
  · simp [ha, wt_apply, h0, hn.symm]
  have he : ∀ i : ℕ, wt χ i a * (ζ ^ (r*i))⁻¹ = (χ a / ζ^r)^i := by
    intro i
    rw [wt_apply, ite_eq_right ha, pow_mul, div_pow, div_eq_mul_inv]
  simp_rw [he]
  by_cases h : χ a = ζ^r
  · simp [h, div_self hn]
  rw [ite_eq_right h]
  have hne : χ a / ζ ^ r - 1 ≠ 0 := sub_ne_zero.mpr (mt (div_eq_one_iff_eq hn).mp h)
  apply (mul_eq_zero.mp (show (∑ i ∈ range d, (χ a / ζ ^ r) ^ i) *
    (χ a / ζ ^ r - 1) = 0 from ?_)).resolve_right hne
  rw [geom_sum_mul, div_pow, hp a ha, ← pow_mul, mul_comm r d, pow_mul, hζ.pow_eq_one]
  simp

lemma orthogonal3 (hd : 2 ≤ d) (hζ : IsPrimitiveRoot ζ d) (h0 : χ 0 = 0)
    (hp : ∀ x : F, x ≠ 0 → χ x ^ d = 1) (r s u : ℕ) (a b c : F) :
    (∑ i ∈ range d, ∑ j ∈ range d, ∑ k ∈ range d,
      wt χ i a * wt χ j b * wt χ k c * (ζ ^ (r*i+s*j+u*k))⁻¹) =
      if χ a = ζ^r ∧ χ b = ζ^s ∧ χ c = ζ^u then (d : ℂ)^3 else 0 := by
  let v := fun (x : F) (m i : ℕ) => wt χ i x * (ζ ^ (m*i))⁻¹
  have he : (∑ i ∈ range d, ∑ j ∈ range d, ∑ k ∈ range d,
      wt χ i a * wt χ j b * wt χ k c * (ζ ^ (r*i+s*j+u*k))⁻¹) =
      (∑ i ∈ range d, v a r i) * (∑ j ∈ range d, v b s j) * (∑ k ∈ range d, v c u k) := by
    rw [mul_assoc]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    simp only [v, pow_add, mul_inv_rev]
    ring
  rw [he]
  unfold v
  rw [orthogonal χ hd hζ h0 hp, orthogonal χ hd hζ h0 hp, orthogonal χ hd hζ h0 hp]
  split_ifs <;> first | ring1 | tauto

lemma count {α : Type} [Fintype α] (hd : 2 ≤ d) (hζ : IsPrimitiveRoot ζ d) (h0 : χ 0 = 0)
    (hp : ∀ x : F, x ≠ 0 → χ x ^ d = 1) (r s u : ℕ) (a b c : α → F)
    (U : ℕ → ℕ → ℕ → ℂ)
    (hU : ∀ i ∈ range d, ∀ j ∈ range d, ∀ k ∈ range d,
      (∑ x : α, wt χ i (a x) * wt χ j (b x) * wt χ k (c x)) = U i j k) :
    (d : ℂ)^3 * ((univ.filter fun x => χ (a x) = ζ^r ∧ χ (b x) = ζ^s ∧ χ (c x) = ζ^u).card : ℂ) =
      ∑ i ∈ range d, ∑ j ∈ range d, ∑ k ∈ range d, U i j k * (ζ^(r*i+s*j+u*k))⁻¹ := by
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
  simp_rw [← orthogonal3 χ hd hζ h0 hp r s u]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [← hU i hi j hj k hk, sum_mul]

end
end GHThree
