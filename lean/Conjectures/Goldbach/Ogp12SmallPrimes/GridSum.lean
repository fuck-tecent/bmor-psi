import Conjectures.Goldbach.Ogp12SmallPrimes.Grid

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField Filter Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardMixedGrid MaynardFiniteRay MaynardIdealGrid
open scoped Classical nonZeroDivisors
noncomputable section

variable {D : ℕ} [NeZero D]

def gridBall (D : ℕ) [NeZero D] (R : ℝ) := (imagQuad_elemBall_finite D ⌊R ^ 2⌋₊).toFinset

lemma in_gridBall {R : ℝ} {y : 𝓞 (ImagQuad D)} (hy : ‖emb y‖ ≤ R) : y ∈ gridBall D R := by
  rw [gridBall, Set.Finite.mem_toFinset]
  exact Nat.le_floor ((quad_norm_sq y).symm.le.trans (pow_le_pow_left₀ (norm_nonneg _) hy 2))

lemma gridBall_card {R : ℝ} (hR : 1 ≤ R) : ((gridBall D R).card : ℝ) ≤ 36 * D ^ 2 * R ^ 2 := by
  have hp : 1 ≤ ⌊R ^ 2⌋₊ := Nat.le_floor (by simpa using one_le_pow₀ (n := 2) hR)
  refine (integral_ball_count D _ hp _ (fun y hy => (Set.Finite.mem_toFinset _).mp hy)).trans ?_
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (sq_nonneg _)) (by positivity)

lemma grid_sum_bound {S H L : ℝ} (hS : 1 ≤ S) (hH : 1 ≤ H) (hL : 1 ≤ L)
    (f : 𝓞 (ImagQuad D) → ℝ) (hsupp : ∀ y, f y ≠ 0 → ‖emb y‖ ≤ 2 * H * S ^ 2)
    (htiny : ∀ y, f y ≤ 2) (hbig : ∀ y, S ≤ ‖emb y‖ → f y ≤ 6 * L * H / S) :
    (∑ᶠ y, f y) ≤ 936 * D ^ 2 * L * H ^ 3 * S ^ 3 := by
  let s := gridBall D S
  let t := gridBall D (2 * H * S ^ 2)
  have hS0 := zero_lt_one.trans_le hS
  have hH0 := zero_lt_one.trans_le hH
  have hL0 := zero_lt_one.trans_le hL
  have hR : 1 ≤ 2 * H * S ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hS)
  have hs : Function.support f ⊆ (t : Set (𝓞 (ImagQuad D))) := fun y hy => in_gridBall (hsupp y hy)
  rw [finsum_eq_sum_of_support_subset _ hs]
  have hh (y : 𝓞 (ImagQuad D)) : f y ≤ (if y ∈ s then (2:ℝ) else 0) + 6 * L * H / S := by
    split_ifs with hy
    · exact (htiny y).trans (le_add_of_nonneg_right (by positivity))
    · rw [zero_add]
      exact hbig y (le_of_not_ge (fun hl => hy (in_gridBall hl)))
  refine (sum_le_sum (fun y _ => hh y)).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hsmall := (Nat.cast_le.mpr (card_le_card (show t.filter (fun y => y ∈ s) ⊆ s from
    fun _ h => (mem_filter.mp h).2))).trans (gridBall_card hS)
  refine (add_le_add (mul_le_mul_of_nonneg_right hsmall (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_right (gridBall_card hR) (by positivity : 0 ≤ 6 * L * H / S))).trans ?_
  have h1 : 1 ≤ L * H ^ 3 * S := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hH)) hS
  have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ 36 * (D : ℝ) ^ 2 * S ^ 2 * 2) h1
  refine (add_le_add_left h2 _).trans_eq ?_
  field_simp
  ring

theorem periodic_grid_sum {ψ : Arch (ImagQuad D) → ℂ} {L : ℝ} (hψ : GoodMode ψ L)
    {a N : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ N) {H : ℝ} (hH : 1 ≤ H)
    (t : 𝓞 (ImagQuad D)) (ht : ‖emb t‖ ≤ a * H) (F : 𝓞 (ImagQuad D) → ℂ)
    (hf : ∀ y, ‖F y‖ ≤ 1) (hp : ∀ y, F (a * y + t) = F (a * y)) :
    (∑ᶠ y, ‖F (a * y + t) * smWeight ψ (a ^ 2 * N) (a * y + t) -
      F (a * y) * smWeight ψ (a ^ 2 * N) (a * y)‖) ≤
       936 * D ^ 2 * L * H ^ 3 * (N : ℝ) ^ (3 / 4 : ℝ) := by
  let S := (N : ℝ) ^ (1 / 4 : ℝ)
  have hS : 1 ≤ S := Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by norm_num)
  have hN : (N : ℝ) = (S ^ 2) ^ 2 := by
    unfold S; rw [← pow_mul, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
  have he : (N : ℝ) ^ (3 / 4 : ℝ) = S ^ 3 := by
    unfold S; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
  have hm : 1 ≤ a ^ 2 * N := Nat.mul_pos (Nat.pow_pos ha) hn
  simp only [he, hp, ← mul_sub, norm_mul]
  apply grid_sum_bound hS hH hψ.one_le
  · intro y hy
    by_cases h : smWeight ψ (a ^ 2 * N) ((a : 𝓞 (ImagQuad D)) * y + t) = 0
    · apply grid_support (ψ := ψ) ha hS hH hN (t := 0) (by simp; positivity)
      rw [add_zero]; exact fun hz => hy (by simp [h, hz])
    exact grid_support ha hS hH hN ht h
  · intro y
    refine (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans ((norm_sub_le _ _).trans ?_)
    exact (add_le_add (MaynardMixedGrid.norm_smWeight_le_one hψ _ _)
      (MaynardMixedGrid.norm_smWeight_le_one hψ _ _)).trans (by norm_num)
  · intro y hy
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (grid_outer hψ ha hm hS hH ht hy)

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform
