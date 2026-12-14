import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightExtension
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.CombinedWeightedOrderAndFinitePlaceIdeal
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.UnitHeight
section

open Height Module NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem Real

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem FinitePlace.apply_units_eq_one (v : FinitePlace K) (u : (𝓞 K)ˣ) :
    v ((u : 𝓞 K) : K) = 1 := by
  have hmul : v ((u : 𝓞 K) : K) * v (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
    rw [← map_mul]; norm_num
  have hu := FinitePlace.apply_le_one v (u : 𝓞 K)
  have hu' := FinitePlace.apply_le_one v ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  nlinarith [v.pos_iff.mpr (Units.coe_ne_zero u), v.pos_iff.mpr (Units.coe_ne_zero u⁻¹)]

namespace Units

theorem mulHeight₁_eq_prod_infinitePlace (u : (𝓞 K)ˣ) :
    mulHeight₁ ((u : 𝓞 K) : K)
      = ∏ w : InfinitePlace K, max (w ((u : 𝓞 K) : K)) 1 ^ w.mult := by
  rw [NumberField.mulHeight₁_eq]
  simp [FinitePlace.apply_units_eq_one]

theorem logHeight₁_eq_sum_infinitePlace (u : (𝓞 K)ˣ) :
    logHeight₁ ((u : 𝓞 K) : K)
      = ∑ w : InfinitePlace K, w.mult * log⁺ (w ((u : 𝓞 K) : K)) := by
  rw [NumberField.logHeight₁_eq]
  simp [FinitePlace.apply_units_eq_one]

theorem logHeight₁_eq_sum_posPart (u : (𝓞 K)ˣ) :
    logHeight₁ ((u : 𝓞 K) : K)
      = ∑ w : InfinitePlace K, ((w.mult : ℝ) * log (w ((u : 𝓞 K) : K)))⁺ := by
  refine (logHeight₁_eq_sum_infinitePlace u).trans (Finset.sum_congr rfl fun w _ ↦ ?_)
  rw [posLog_apply, posPart_def, mul_max_of_nonneg _ _ (Nat.cast_nonneg w.mult), mul_zero,
    max_comm]

private theorem two_mul_mul_max_eq (c a : ℝ) (hc : 0 ≤ c) :
    2 * (c * max 0 a) = |c * a| + c * a := by
  rw [mul_max_of_nonneg _ _ hc, mul_zero, abs_mul, abs_of_nonneg hc]
  rcases le_or_gt 0 a with h | h
  · rw [abs_of_nonneg h, max_eq_right (mul_nonneg hc h)]; ring
  · rw [abs_of_neg h, max_eq_left (by nlinarith)]; ring

theorem two_mul_logHeight₁_eq_sum_abs (u : (𝓞 K)ˣ) :
    2 * logHeight₁ ((u : 𝓞 K) : K)
      = ∑ w : InfinitePlace K, |(w.mult : ℝ) * log (w ((u : 𝓞 K) : K))| := by
  have key : ∀ w : InfinitePlace K,
      2 * ((w.mult : ℝ) * log⁺ (w ((u : 𝓞 K) : K)))
        = |(w.mult : ℝ) * log (w ((u : 𝓞 K) : K))| + (w.mult : ℝ) * log (w ((u : 𝓞 K) : K)) :=
    fun w ↦ by rw [posLog_apply]; exact two_mul_mul_max_eq _ _ (Nat.cast_nonneg _)
  rw [logHeight₁_eq_sum_infinitePlace, Finset.mul_sum, Finset.sum_congr rfl fun w _ ↦ key w,
    Finset.sum_add_distrib, sum_mult_mul_log u, add_zero]

open scoped Classical in

private theorem mult_w₀_mul_log_eq (u : (𝓞 K)ˣ) :
    ((w₀ : InfinitePlace K).mult : ℝ) * log (w₀ ((u : 𝓞 K) : K))
      = -∑ w : {w : InfinitePlace K // w ≠ w₀}, logEmbedding K (Additive.ofMul u) w := by
  rw [sum_logEmbedding_component u]; ring

open scoped Classical in

theorem logHeight₁_eq_sum_posPart_logEmbedding (u : (𝓞 K)ˣ) :
    logHeight₁ ((u : 𝓞 K) : K)
      = (∑ w : {w : InfinitePlace K // w ≠ w₀}, (logEmbedding K (Additive.ofMul u) w)⁺)
        + (-∑ w : {w : InfinitePlace K // w ≠ w₀}, logEmbedding K (Additive.ofMul u) w)⁺ := by
  rw [logHeight₁_eq_sum_posPart, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K),
    mult_w₀_mul_log_eq u, add_comm]
  rfl

open scoped Classical in

theorem two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum (u : (𝓞 K)ˣ) :
    2 * logHeight₁ ((u : 𝓞 K) : K)
      = (∑ w : {w : InfinitePlace K // w ≠ w₀}, |logEmbedding K (Additive.ofMul u) w|)
        + |∑ w : {w : InfinitePlace K // w ≠ w₀}, logEmbedding K (Additive.ofMul u) w| := by
  rw [two_mul_logHeight₁_eq_sum_abs,
    Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), mult_w₀_mul_log_eq u, abs_neg, add_comm]
  rfl

open scoped Classical in

theorem sum_abs_logEmbedding_le_two_mul_logHeight₁ (u : (𝓞 K)ˣ) :
    (∑ w : {w : InfinitePlace K // w ≠ w₀}, |logEmbedding K (Additive.ofMul u) w|)
      ≤ 2 * logHeight₁ ((u : 𝓞 K) : K) := by
  rw [two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum]
  linarith [abs_nonneg
    (∑ w : {w : InfinitePlace K // w ≠ w₀}, logEmbedding K (Additive.ofMul u) w)]

open scoped Classical in

theorem logHeight₁_le_sum_abs_logEmbedding (u : (𝓞 K)ˣ) :
    logHeight₁ ((u : 𝓞 K) : K)
      ≤ ∑ w : {w : InfinitePlace K // w ≠ w₀}, |logEmbedding K (Additive.ofMul u) w| := by
  have htri := Finset.abs_sum_le_sum_abs
    (fun w : {w : InfinitePlace K // w ≠ w₀} ↦ logEmbedding K (Additive.ofMul u) w) Finset.univ
  have h := two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum u
  linarith

open scoped Classical in

theorem logHeight₁_eq_sum_posPart_logEmbedding_iff (u : (𝓞 K)ˣ) :
    logHeight₁ ((u : 𝓞 K) : K)
        = ∑ w : {w : InfinitePlace K // w ≠ w₀}, (logEmbedding K (Additive.ofMul u) w)⁺
      ↔ w₀ ((u : 𝓞 K) : K) ≤ 1 := by
  have hm : (0 : ℝ) < ((w₀ : InfinitePlace K).mult : ℝ) := by
    exact_mod_cast (w₀ : InfinitePlace K).mult_pos
  have hlog : log (w₀ ((u : 𝓞 K) : K)) ≤ 0 ↔ w₀ ((u : 𝓞 K) : K) ≤ 1 := by
    rw [← Real.log_one]
    exact Real.log_le_log_iff (pos_at_place u w₀) one_pos
  rw [logHeight₁_eq_sum_posPart_logEmbedding u, add_eq_left, posPart_eq_zero,
    ← mult_w₀_mul_log_eq u, ← hlog]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

open scoped Classical in

theorem two_mul_logHeight₁_eq_sum_abs_logEmbedding_iff (u : (𝓞 K)ˣ) :
    2 * logHeight₁ ((u : 𝓞 K) : K)
        = ∑ w : {w : InfinitePlace K // w ≠ w₀}, |logEmbedding K (Additive.ofMul u) w|
      ↔ w₀ ((u : 𝓞 K) : K) = 1 := by
  rw [two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum u, add_eq_left, abs_eq_zero,
    ← neg_eq_zero, ← mult_w₀_mul_log_eq u, mult_log_place_eq_zero]

open scoped Classical in

theorem norm_logEmbedding_le_two_mul_logHeight₁ (u : (𝓞 K)ˣ) :
    ‖logEmbedding K (Additive.ofMul u)‖ ≤ 2 * logHeight₁ ((u : 𝓞 K) : K) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w ↦ ?_
  refine le_trans ?_ (sum_abs_logEmbedding_le_two_mul_logHeight₁ u)
  exact Finset.single_le_sum (f := fun w : {w : InfinitePlace K // w ≠ w₀} ↦
    |logEmbedding K (Additive.ofMul u) w|) (fun i _ ↦ abs_nonneg _) (Finset.mem_univ w)

open scoped Classical in
private theorem card_ne_w₀ : Fintype.card {w : InfinitePlace K // w ≠ w₀} = rank K := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, rank]

open scoped Classical in

theorem logHeight₁_le_rank_mul_norm_logEmbedding (u : (𝓞 K)ˣ) :
    logHeight₁ ((u : 𝓞 K) : K) ≤ rank K * ‖logEmbedding K (Additive.ofMul u)‖ := by
  refine (logHeight₁_le_sum_abs_logEmbedding u).trans ?_
  have h := Finset.sum_le_card_nsmul (Finset.univ : Finset {w : InfinitePlace K // w ≠ w₀})
    (fun w ↦ |logEmbedding K (Additive.ofMul u) w|) ‖logEmbedding K (Additive.ofMul u)‖
    fun w _ ↦ by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (logEmbedding K (Additive.ofMul u)) w
  rwa [Finset.card_univ, card_ne_w₀, nsmul_eq_mul] at h

theorem finite_setOf_logHeight₁_le (B : ℝ) :
    {u : (𝓞 K)ˣ | logHeight₁ ((u : 𝓞 K) : K) ≤ B}.Finite := by
  refine Set.Finite.of_finite_image (f := fun u : (𝓞 K)ˣ ↦ ((u : 𝓞 K) : K)) ?_ ?_
  · exact (NumberField.finite_setOfPred_logHeight₁_le K B).subset
      (by rintro _ ⟨u, hu, rfl⟩; exact hu)
  · exact Set.injOn_of_injective (Units.coe_injective K)

open scoped Classical in

theorem absLogHeight₁_le_sum_abs_logEmbedding_div (u : (𝓞 K)ˣ) :
    absLogHeight₁ ((u : 𝓞 K) : K)
      ≤ (∑ w : {w : InfinitePlace K // w ≠ w₀}, |logEmbedding K (Additive.ofMul u) w|)
          / finrank ℚ K := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))
  rw [absLogHeight₁_eq]
  gcongr
  exact logHeight₁_le_sum_abs_logEmbedding u

open scoped Classical in

theorem sum_abs_logEmbedding_le_two_mul_finrank_mul_absLogHeight₁ (u : (𝓞 K)ˣ) :
    (∑ w : {w : InfinitePlace K // w ≠ w₀}, |logEmbedding K (Additive.ofMul u) w|)
      ≤ 2 * finrank ℚ K * absLogHeight₁ ((u : 𝓞 K) : K) := by
  have hd : (finrank ℚ K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hcancel : 2 * (finrank ℚ K : ℝ) * (logHeight₁ ((u : 𝓞 K) : K) / finrank ℚ K)
      = 2 * logHeight₁ ((u : 𝓞 K) : K) := by field_simp
  rw [absLogHeight₁_eq, hcancel]
  exact sum_abs_logEmbedding_le_two_mul_logHeight₁ u

section Examples

open scoped Classical in

example (r : ℝ) : ((unitLattice K : Set (logSpace K)) ∩ Metric.closedBall 0 r).Finite := by
  refine ((finite_setOf_logHeight₁_le (K := K) (rank K * r)).image
    (fun u ↦ logEmbedding K (Additive.ofMul u))).subset ?_
  rintro x ⟨hx, hball⟩
  obtain ⟨y, -, rfl⟩ := hx
  refine ⟨y.toMul, ?_, rfl⟩
  have hle := logHeight₁_le_rank_mul_norm_logEmbedding (K := K) y.toMul
  have hnorm : ‖logEmbedding K (Additive.ofMul y.toMul)‖ ≤ r := by
    simpa using mem_closedBall_zero_iff.mp hball
  have hrank : (0 : ℝ) ≤ rank K := Nat.cast_nonneg _
  simp only [Set.mem_ofPred_eq]
  nlinarith

end Examples

end Units

end NumberField
