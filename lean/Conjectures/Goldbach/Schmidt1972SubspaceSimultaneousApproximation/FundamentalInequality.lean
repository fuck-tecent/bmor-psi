import Mathlib.NumberTheory.Height.NumberField
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.PlacesOverFinite
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.CombinedExtractionAndPlacesOverInfinite
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.FundamentalInequality
section

open Height

namespace NumberField

section Finprod

variable {α : Type*}

private theorem hasFiniteMulSupport_mulIndicator (s : Finset α) (f : α → ℝ) :
    Function.HasFiniteMulSupport ((s : Set α).mulIndicator f) := by
  refine Set.Finite.subset s.finite_toSet fun a ha ↦ ?_
  simp only [Function.mem_mulSupport, Set.mulIndicator_apply_ne_one] at ha
  exact ha.1

private theorem finprod_mulIndicator_eq_prod (s : Finset α) (f : α → ℝ) :
    (∏ᶠ a, (s : Set α).mulIndicator f a) = ∏ a ∈ s, f a := by
  rw [← finprod_mem_def, finprod_mem_coe_finset]

private theorem prod_le_finprod_of_one_le {f : α → ℝ} (s : Finset α) (hf : ∀ a, 1 ≤ f a)
    (hfin : Function.HasFiniteMulSupport f) : ∏ a ∈ s, f a ≤ ∏ᶠ a, f a := by
  rw [← finprod_mulIndicator_eq_prod s f]
  exact finprod_le_finprod₀ (hasFiniteMulSupport_mulIndicator s f)
    (fun a ↦ le_trans zero_le_one (Set.one_le_mulIndicator (fun b _ ↦ hf b) a)) hfin
    (Set.mulIndicator_le_self' fun b _ ↦ hf b)

private theorem finprod_le_prod_of_le_one {f : α → ℝ} (s : Finset α) (hf0 : ∀ a, 0 ≤ f a)
    (hf : ∀ a, f a ≤ 1) (hfin : Function.HasFiniteMulSupport f) : ∏ᶠ a, f a ≤ ∏ a ∈ s, f a := by
  rw [← finprod_mulIndicator_eq_prod s f]
  exact finprod_le_finprod₀ hfin hf0 (hasFiniteMulSupport_mulIndicator s f)
    (Set.le_mulIndicator (fun _ _ ↦ le_rfl) fun b _ ↦ hf b)

end Finprod

variable {K : Type*} [Field K] [NumberField K]

theorem FinitePlace.hasFiniteMulSupport_max_one {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v x) 1 :=
  Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v hv ↦ by
    simp only [Function.mem_mulSupport] at hv ⊢
    exact fun h ↦ hv (by rw [h, max_self])

theorem FinitePlace.hasFiniteMulSupport_min_one {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ min 1 (v x) :=
  Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v hv ↦ by
    simp only [Function.mem_mulSupport] at hv ⊢
    exact fun h ↦ hv (by rw [h, min_self])

variable (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))

theorem prod_apply_le_mulHeight₁ {x : K} (hx : x ≠ 0) :
    (∏ v ∈ Sinf, v x ^ v.mult) * ∏ v ∈ Sfin, v x ≤ mulHeight₁ x := by
  rw [mulHeight₁_eq]
  have hinf : (∏ v ∈ Sinf, v x ^ v.mult) ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult :=
    calc (∏ v ∈ Sinf, v x ^ v.mult) ≤ ∏ v ∈ Sinf, max (v x) 1 ^ v.mult :=
          Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (apply_nonneg _ _) _)
            fun v _ ↦ pow_le_pow_left₀ (apply_nonneg _ _) (le_max_left _ _) _
      _ ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult :=
          Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
            (fun v _ ↦ pow_nonneg (le_trans (apply_nonneg _ _) (le_max_left _ _)) _)
            fun v _ _ ↦ one_le_pow₀ (le_max_right _ _)
  have hfin : (∏ v ∈ Sfin, v x) ≤ ∏ᶠ v : FinitePlace K, max (v x) 1 :=
    calc (∏ v ∈ Sfin, v x) ≤ ∏ v ∈ Sfin, max (v x) 1 :=
          Finset.prod_le_prod₀ (fun v _ ↦ apply_nonneg _ _) fun v _ ↦ le_max_left _ _
      _ ≤ ∏ᶠ v : FinitePlace K, max (v x) 1 :=
          prod_le_finprod_of_one_le _ (fun _ ↦ le_max_right _ _)
            (FinitePlace.hasFiniteMulSupport_max_one hx)
  exact mul_le_mul hinf hfin (Finset.prod_nonneg fun v _ ↦ apply_nonneg _ _)
    (Finset.prod_nonneg fun v _ ↦ pow_nonneg (le_trans (apply_nonneg _ _) (le_max_left _ _)) _)

theorem prod_apply_pos {x : K} (hx : x ≠ 0) :
    0 < (∏ v ∈ Sinf, v x ^ v.mult) * ∏ v ∈ Sfin, v x :=
  mul_pos (Finset.prod_pos fun _ _ ↦ pow_pos (InfinitePlace.pos_iff.mpr hx) _)
    (Finset.prod_pos fun _ _ ↦ FinitePlace.pos_iff.mpr hx)

theorem inv_mulHeight₁_le_prod_apply {x : K} (hx : x ≠ 0) :
    (mulHeight₁ x)⁻¹ ≤ (∏ v ∈ Sinf, v x ^ v.mult) * ∏ v ∈ Sfin, v x := by
  have h := prod_apply_le_mulHeight₁ Sinf Sfin (inv_ne_zero hx)
  rw [mulHeight₁_inv] at h
  have heq : (∏ v ∈ Sinf, v x⁻¹ ^ v.mult) * ∏ v ∈ Sfin, v x⁻¹
      = ((∏ v ∈ Sinf, v x ^ v.mult) * ∏ v ∈ Sfin, v x)⁻¹ := by
    rw [mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
    refine congrArg₂ _ (Finset.prod_congr rfl fun v _ ↦ ?_)
      (Finset.prod_congr rfl fun v _ ↦ map_inv₀ _ _)
    rw [map_inv₀, inv_pow]
  rw [heq] at h
  exact (inv_le_comm₀ (prod_apply_pos Sinf Sfin hx) (mulHeight₁_pos x)).mp h

theorem prod_min_one_apply_eq_inv_mulHeight₁ {x : K} (hx : x ≠ 0) :
    ((∏ v : InfinitePlace K, min 1 (v x) ^ v.mult) * ∏ᶠ v : FinitePlace K, min 1 (v x))
      = (mulHeight₁ x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have hAC : ((∏ v : InfinitePlace K, min 1 (v x) ^ v.mult)
      * ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult) = ∏ v : InfinitePlace K, v x ^ v.mult := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [← mul_pow, max_comm, min_mul_max, one_mul]
  have hBD : ((∏ᶠ v : FinitePlace K, min 1 (v x)) * ∏ᶠ v : FinitePlace K, max (v x) 1)
      = ∏ᶠ v : FinitePlace K, v x := by
    rw [← finprod_mul_distrib (FinitePlace.hasFiniteMulSupport_min_one hx)
      (FinitePlace.hasFiniteMulSupport_max_one hx)]
    exact finprod_congr fun v ↦ by rw [max_comm, min_mul_max, one_mul]
  calc ((∏ v : InfinitePlace K, min 1 (v x) ^ v.mult) * ∏ᶠ v : FinitePlace K, min 1 (v x))
        * mulHeight₁ x
      = ((∏ v : InfinitePlace K, min 1 (v x) ^ v.mult)
          * ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult)
        * ((∏ᶠ v : FinitePlace K, min 1 (v x)) * ∏ᶠ v : FinitePlace K, max (v x) 1) := by
        rw [mulHeight₁_eq]; ring
    _ = (∏ v : InfinitePlace K, v x ^ v.mult) * ∏ᶠ v : FinitePlace K, v x := by rw [hAC, hBD]
    _ = 1 := prod_abs_eq_one hx

theorem finprod_min_one_le_prod {x : K} (hx : x ≠ 0) :
    (∏ᶠ v : FinitePlace K, min 1 (v x)) ≤ ∏ v ∈ Sfin, min 1 (v x) :=
  finprod_le_prod_of_le_one _ (fun _ ↦ le_min zero_le_one (apply_nonneg _ _))
    (fun _ ↦ min_le_left _ _) (FinitePlace.hasFiniteMulSupport_min_one hx)

theorem inv_mulHeight₁_le_prod_min_one_apply {x : K} (hx : x ≠ 0) :
    (mulHeight₁ x)⁻¹
      ≤ (∏ v ∈ Sinf, min 1 (v x) ^ v.mult) * ∏ v ∈ Sfin, min 1 (v x) := by
  rw [← prod_min_one_apply_eq_inv_mulHeight₁ hx]
  have hle0 : ∀ v : InfinitePlace K, 0 ≤ min 1 (v x) :=
    fun _ ↦ le_min zero_le_one (apply_nonneg _ _)
  have hinf : (∏ v : InfinitePlace K, min 1 (v x) ^ v.mult)
      ≤ ∏ v ∈ Sinf, min 1 (v x) ^ v.mult :=
    Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
      (fun v _ ↦ pow_nonneg (hle0 v) _) fun v _ _ ↦ pow_le_one₀ (hle0 v) (min_le_left _ _)
  have hfin : (∏ᶠ v : FinitePlace K, min 1 (v x)) ≤ ∏ v ∈ Sfin, min 1 (v x) :=
    finprod_min_one_le_prod Sfin hx
  exact mul_le_mul hinf hfin (finprod_nonneg fun _ ↦ le_min zero_le_one (apply_nonneg _ _))
    (Finset.prod_nonneg fun v _ ↦ pow_nonneg (hle0 v) _)

section OnePlace

variable {F : Type*} [Field F] [NumberField F]

theorem InfinitePlace.max_apply_one_le_mulHeight₁ (w : InfinitePlace F) (x : F) :
    max (w x) 1 ≤ mulHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [mulHeight₁_zero]
  refine max_le ?_ (one_le_mulHeight₁ x)
  have h := prod_apply_le_mulHeight₁ {w} (∅ : Finset (FinitePlace F)) hx
  rw [Finset.prod_singleton, Finset.prod_empty, mul_one] at h
  rcases le_or_gt (w x) 1 with h1 | h1
  · exact le_trans h1 (one_le_mulHeight₁ x)
  · exact le_trans (le_self_pow₀ h1.le InfinitePlace.mult_ne_zero) h

theorem FinitePlace.max_apply_one_le_mulHeight₁ (w : FinitePlace F) (x : F) :
    max (w x) 1 ≤ mulHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [mulHeight₁_zero]
  refine max_le ?_ (one_le_mulHeight₁ x)
  have h := prod_apply_le_mulHeight₁ (∅ : Finset (InfinitePlace F)) {w} hx
  rwa [Finset.prod_singleton, Finset.prod_empty, one_mul] at h

variable [Algebra K F]

theorem max_apply_one_le_mulHeight₁_of_liesOver_infinitePlace (v : InfinitePlace K)
    (w : AbsoluteValue F ℝ) [w.LiesOver v.1] (x : F) : max (w x) 1 ≤ mulHeight₁ x := by
  obtain ⟨w', rfl⟩ := exists_infinitePlace_eq_of_liesOver v w
  exact w'.max_apply_one_le_mulHeight₁ x

theorem max_apply_one_le_mulHeight₁_of_liesOver_finitePlace (v : FinitePlace K)
    (w : AbsoluteValue F ℝ) [w.LiesOver v.1] (x : F) : max (w x) 1 ≤ mulHeight₁ x := by
  obtain ⟨P, t, ht0, ht1, hw⟩ := exists_finitePlace_rpow_eq_of_liesOver v w
  refine le_trans ?_ ((FinitePlace.mk P).max_apply_one_le_mulHeight₁ x)
  rw [hw]
  rcases le_or_gt (FinitePlace.mk P x) 1 with h1 | h1
  · rw [max_eq_right (Real.rpow_le_one (apply_nonneg _ _) h1 ht0.le)]
    exact le_max_right _ _
  · refine max_le_max_right 1 ?_
    calc FinitePlace.mk P x ^ t ≤ FinitePlace.mk P x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1.le ht1
      _ = FinitePlace.mk P x := Real.rpow_one _

end OnePlace

example {x : K} (hx : x ≠ 0) : (1 : ℝ) ≤ mulHeight₁ x := by
  simpa using prod_apply_le_mulHeight₁ (K := K) ∅ ∅ hx

example {x : K} (hx : x ≠ 0) :
    ((∏ v : InfinitePlace K, min 1 (v x) ^ v.mult) * ∏ᶠ v : FinitePlace K, min 1 (v x))
      * mulHeight₁ x = 1 := by
  rw [prod_min_one_apply_eq_inv_mulHeight₁ hx, inv_mul_cancel₀ (mulHeight₁_ne_zero x)]

example : ¬ ((mulHeight₁ (0 : K))⁻¹ ≤ (∏ v : InfinitePlace K, v (0 : K) ^ v.mult)
    * ∏ v ∈ (∅ : Finset (FinitePlace K)), v (0 : K)) := by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rw [Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [zero_pow v₀.mult_ne_zero])]
  simp

end NumberField
