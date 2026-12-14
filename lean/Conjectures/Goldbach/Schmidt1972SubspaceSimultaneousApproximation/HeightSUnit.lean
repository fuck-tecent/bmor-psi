import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightUnitHeight
import Mathlib.RingTheory.DedekindDomain.SInteger

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.SUnit
section

open Function Height IsDedekindDomain Module Real

namespace NumberField
end NumberField
section Scope4
open NumberField

variable {K : Type*} [Field K] [NumberField K]

namespace NumberField.FinitePlace
end NumberField.FinitePlace
section Scope11
open NumberField.FinitePlace

theorem NumberField.FinitePlace.mk_apply_le_one_iff (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    mk v x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  rw [mk_apply, norm_embedding, HeightOneSpectrum.adicAbv_def,
    show (1 : ℝ) = ((1 : NNReal) : ℝ) from rfl, NNReal.coe_le_coe]
  exact WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v)

theorem NumberField.FinitePlace.mk_apply_eq_one_iff (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    mk v x = 1 ↔ v.valuation K x = 1 := by
  rw [mk_apply, norm_embedding, HeightOneSpectrum.adicAbv_def,
    show (1 : ℝ) = ((1 : NNReal) : ℝ) from rfl, NNReal.coe_inj]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ (HeightOneSpectrum.absNorm_ne_zero v)
    (HeightOneSpectrum.one_lt_absNorm_nnreal v).ne'

theorem NumberField.FinitePlace.apply_le_one_iff (w : FinitePlace K) (x : K) :
    w x ≤ 1 ↔ w.maximalIdeal.valuation K x ≤ 1 := by
  rw [← mk_apply_le_one_iff w.maximalIdeal x, mk_maximalIdeal]

theorem NumberField.FinitePlace.apply_eq_one_iff (w : FinitePlace K) (x : K) :
    w x = 1 ↔ w.maximalIdeal.valuation K x = 1 := by
  rw [← mk_apply_eq_one_iff w.maximalIdeal x, mk_maximalIdeal]

end Scope11

theorem Set.mem_integer_iff_finitePlace (S : Set (HeightOneSpectrum (𝓞 K))) (x : K) :
    x ∈ S.integer K ↔ ∀ v ∉ S, FinitePlace.mk v x ≤ 1 :=
  forall₂_congr fun v _ ↦ (FinitePlace.mk_apply_le_one_iff v x).symm

theorem Set.mem_unit_iff_finitePlace (S : Set (HeightOneSpectrum (𝓞 K))) (x : Kˣ) :
    x ∈ S.unit K ↔ ∀ v ∉ S, FinitePlace.mk v (x : K) = 1 :=
  forall₂_congr fun v _ ↦ (FinitePlace.mk_apply_eq_one_iff v (x : K)).symm

theorem Set.mk0_mem_unit_iff_finitePlace (S : Set (HeightOneSpectrum (𝓞 K))) {x : K}
    (hx : x ≠ 0) :
    Units.mk0 x hx ∈ S.unit K ↔ ∀ v ∉ S, FinitePlace.mk v x = 1 :=
  S.mem_unit_iff_finitePlace (Units.mk0 x hx)

theorem Set.mem_integer_of_mem_unit {S : Set (HeightOneSpectrum (𝓞 K))} {x : Kˣ}
    (hx : x ∈ S.unit K) : (x : K) ∈ S.integer K :=
  fun v hv ↦ (hx v hv).le

section Height

variable (S : Set (HeightOneSpectrum (𝓞 K)))

private theorem NumberField.max_mk_apply_one_eq_one {x : K} (hx : x ∈ S.integer K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) : max (FinitePlace.mk v x) 1 = 1 :=
  max_eq_right ((FinitePlace.mk_apply_le_one_iff v x).mpr (hx v hv))

theorem NumberField.mulHeight₁_eq_of_mem_integer {x : K} (hx : x ∈ S.integer K) :
    mulHeight₁ x
      = (∏ w : InfinitePlace K, max (w x) 1 ^ w.mult)
        * ∏ᶠ v ∈ S, max (FinitePlace.mk v x) 1 := by
  rw [NumberField.mulHeight₁_eq]
  congr 1
  rw [← finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply]
  rw [← finprod_mem_univ]
  refine finprod_mem_inter_mulSupport_eq' _ Set.univ S fun v hv ↦ ?_
  simp only [Set.mem_univ, true_iff]
  by_contra hvS
  exact hv (max_mk_apply_one_eq_one S hx hvS)

theorem NumberField.logHeight₁_eq_of_mem_integer {x : K} (hx : x ∈ S.integer K) :
    logHeight₁ x
      = (∑ w : InfinitePlace K, w.mult * log⁺ (w x))
        + ∑ᶠ v ∈ S, log⁺ (FinitePlace.mk v x) := by
  rw [NumberField.logHeight₁_eq]
  congr 1
  rw [← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply]
  rw [← finsum_mem_univ]
  refine finsum_mem_inter_support_eq' _ Set.univ S fun v hv ↦ ?_
  simp only [Set.mem_univ, true_iff]
  by_contra hvS
  refine hv ?_
  change log⁺ (FinitePlace.mk v x) = 0
  rw [posLog_eq_log_max_one (apply_nonneg _ _), max_comm,
    max_mk_apply_one_eq_one S hx hvS, log_one]

theorem NumberField.mulHeight₁_eq_of_mem_unit {x : Kˣ} (hx : x ∈ S.unit K) :
    mulHeight₁ (x : K)
      = (∏ w : InfinitePlace K, max (w (x : K)) 1 ^ w.mult)
        * ∏ᶠ v ∈ S, max (FinitePlace.mk v (x : K)) 1 :=
  mulHeight₁_eq_of_mem_integer S (Set.mem_integer_of_mem_unit hx)

theorem NumberField.logHeight₁_eq_of_mem_unit {x : Kˣ} (hx : x ∈ S.unit K) :
    logHeight₁ (x : K)
      = (∑ w : InfinitePlace K, w.mult * log⁺ (w (x : K)))
        + ∑ᶠ v ∈ S, log⁺ (FinitePlace.mk v (x : K)) :=
  logHeight₁_eq_of_mem_integer S (Set.mem_integer_of_mem_unit hx)

end Height

theorem NumberField.mulHeight₁_eq_prod_of_mem_integer (S : Finset (HeightOneSpectrum (𝓞 K))) {x : K}
    (hx : x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) :
    mulHeight₁ x
      = (∏ w : InfinitePlace K, max (w x) 1 ^ w.mult)
        * ∏ v ∈ S, max (FinitePlace.mk v x) 1 := by
  rw [mulHeight₁_eq_of_mem_integer _ hx, finprod_mem_coe_finset]

private theorem NumberField.hasFiniteMulSupport_max_mk_apply_one {x : K} (hx : x ≠ 0) :
    HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 K) ↦ max (FinitePlace.mk v x) 1 := by
  have h := FinitePlace.hasFiniteMulSupport (K := K) hx
  refine Set.Finite.subset (h.preimage
    (FinitePlace.equivHeightOneSpectrum (K := K)).symm.injective.injOn) fun v hv ↦ ?_
  simp only [Set.mem_preimage, mem_mulSupport] at hv ⊢
  intro hone
  exact hv (by rw [show FinitePlace.mk v x = 1 from hone, max_self])

theorem NumberField.mulHeight₁_eq_iff_mem_integer (S : Set (HeightOneSpectrum (𝓞 K))) {x : K} (hx : x ≠ 0) :
    mulHeight₁ x
        = (∏ w : InfinitePlace K, max (w x) 1 ^ w.mult)
          * ∏ᶠ v ∈ S, max (FinitePlace.mk v x) 1
      ↔ x ∈ S.integer K := by
  refine ⟨fun h v hv ↦ ?_, mulHeight₁_eq_of_mem_integer S⟩
  rw [← FinitePlace.mk_apply_le_one_iff]
  have hone : ∀ w : HeightOneSpectrum (𝓞 K), (1 : ℝ) ≤ max (FinitePlace.mk w x) 1 :=
    fun w ↦ le_max_right _ _
  have hfin := hasFiniteMulSupport_max_mk_apply_one (K := K) hx
  have harch : (∏ w : InfinitePlace K, max (w x) 1 ^ w.mult) ≠ 0 :=
    (Finset.prod_pos fun w _ ↦ pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _).ne'

  have hall : ∏ᶠ w : HeightOneSpectrum (𝓞 K), max (FinitePlace.mk w x) 1
      = ∏ᶠ w ∈ S, max (FinitePlace.mk w x) 1 := by
    rw [NumberField.mulHeight₁_eq] at h
    replace h := mul_left_cancel₀ harch h
    rw [← finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm] at h
    simpa only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply] using h

  have hsplit := finprod_mem_inter_mul_sdiff'
    (f := fun w : HeightOneSpectrum (𝓞 K) ↦ max (FinitePlace.mk w x) 1) (s := Set.univ) S
    (by rw [Set.univ_inter]; exact hfin)
  rw [Set.univ_inter, ← Set.compl_eq_univ_sdiff, finprod_mem_univ, hall] at hsplit
  have hSpos : (0 : ℝ) < ∏ᶠ w ∈ S, max (FinitePlace.mk w x) 1 :=
    lt_of_lt_of_le zero_lt_one (one_le_finprod fun w ↦ one_le_finprod fun _ ↦ hone w)
  have hcompl : ∏ᶠ w ∈ Sᶜ, max (FinitePlace.mk w x) 1 = 1 :=
    mul_left_cancel₀ hSpos.ne' (by rw [mul_one]; exact hsplit)

  have hsing := finprod_mem_inter_mul_sdiff'
    (f := fun w : HeightOneSpectrum (𝓞 K) ↦ max (FinitePlace.mk w x) 1) (s := Sᶜ) {v}
    (hfin.subset Set.inter_subset_right)
  rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hv), finprod_mem_singleton,
    hcompl] at hsing
  have hrest : (1 : ℝ) ≤ ∏ᶠ w ∈ (Sᶜ \ {v} : Set (HeightOneSpectrum (𝓞 K))),
      max (FinitePlace.mk w x) 1 :=
    one_le_finprod fun w ↦ one_le_finprod fun _ ↦ hone w
  have key := mul_le_mul_of_nonneg_left hrest (le_trans zero_le_one (hone v))
  rw [mul_one, hsing] at key
  exact le_of_max_le_left key

namespace NumberField.Units
end NumberField.Units
section Scope166
open NumberField.Units

theorem NumberField.Units.valuation_eq_one (v : HeightOneSpectrum (𝓞 K)) (u : (𝓞 K)ˣ) :
    v.valuation K ((u : 𝓞 K) : K) = 1 :=
  (FinitePlace.mk_apply_eq_one_iff v _).mp (FinitePlace.apply_units_eq_one (FinitePlace.mk v) u)

end Scope166

theorem Set.mem_integer_empty_iff {x : K} :
    x ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).integer K ↔ ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = x :=
  ⟨fun hx ↦ HeightOneSpectrum.mem_integers_of_valuation_le_one K x
      fun v ↦ hx v (Set.notMem_empty v),
    fun ⟨a, ha⟩ v _ ↦ ha ▸ v.valuation_le_one a⟩

theorem Set.mem_unit_empty_iff {x : Kˣ} :
    x ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).unit K ↔ ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = (x : K) := by
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (x : K)
      fun v ↦ (hx v (Set.notMem_empty v)).le
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K ((x⁻¹ : Kˣ) : K)
      fun v ↦ ((inv_mem hx) v (Set.notMem_empty v)).le
    have hab : a * b = 1 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [map_mul, ha, hb, map_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩
  · rintro ⟨u, hu⟩ v -
    rw [← hu]
    exact Units.valuation_eq_one v u

namespace NumberField.FinitePlace
end NumberField.FinitePlace
section Scope199
open NumberField.FinitePlace

theorem NumberField.FinitePlace.finprod_apply_ratCast {q : ℚ} (hq : q ≠ 0) :
    ∏ᶠ w : FinitePlace K, w (q : K) = (|(q : ℝ)| ^ finrank ℚ K)⁻¹ := by
  have hK : ((q : ℚ) : K) ≠ 0 := by
    simpa using hq
  rw [prod_eq_inv_abs_norm hK, show ((q : ℚ) : K) = algebraMap ℚ K q from rfl,
    Algebra.norm_algebraMap]
  push_cast [abs_pow]
  ring

end Scope199

section Examples

variable {K : Type*} [Field K] [NumberField K]

example (u : (𝓞 K)ˣ) :
    mulHeight₁ ((u : 𝓞 K) : K)
      = ∏ w : InfinitePlace K, max (w ((u : 𝓞 K) : K)) 1 ^ w.mult := by
  rw [mulHeight₁_eq_of_mem_integer (∅ : Set (HeightOneSpectrum (𝓞 K)))
    fun v _ ↦ (Units.valuation_eq_one v u).le, finprod_mem_empty, mul_one]

example (u : (𝓞 K)ˣ) (hu : ((u : 𝓞 K) : K) ≠ 0) :
    Units.mk0 _ hu ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).unit K :=
  Set.mem_unit_empty_iff.mpr ⟨u, rfl⟩

example : ∏ᶠ w : FinitePlace K, w ((2 : ℚ) : K) = ((2 : ℝ) ^ finrank ℚ K)⁻¹ := by
  rw [FinitePlace.finprod_apply_ratCast (K := K) (by norm_num : (2 : ℚ) ≠ 0)]
  norm_num

example : mulHeight₁ (((1 : ℚ) / 2 : ℚ) : K)
    ≠ ∏ w : InfinitePlace K, max (w (((1 : ℚ) / 2 : ℚ) : K)) 1 ^ w.mult := by
  have hd : 0 < finrank ℚ K := Module.finrank_pos
  have h2 : ((2 : ℚ) : K) ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).integer K := by
    have he : ((2 : ℚ) : K) = algebraMap (𝓞 K) K (2 : 𝓞 K) := by rw [map_ofNat]; push_cast; ring
    rw [he]
    exact Subalgebra.algebraMap_mem _ _
  have hhalf : ∀ w : InfinitePlace K, max (w (((1 : ℚ) / 2 : ℚ) : K)) 1 = 1 := fun w ↦ by
    rw [InfinitePlace.map_ratCast, ← Rat.norm_cast_real]
    push_cast
    rw [Real.norm_eq_abs]
    norm_num
  have htwo : ∀ w : InfinitePlace K, max (w (((2 : ℚ) : K))) 1 = 2 := fun w ↦ by
    rw [InfinitePlace.map_ratCast, ← Rat.norm_cast_real]
    push_cast
    rw [Real.norm_eq_abs]
    norm_num
  have hrhs : (∏ w : InfinitePlace K, max (w (((1 : ℚ) / 2 : ℚ) : K)) 1 ^ w.mult) = 1 :=
    Finset.prod_eq_one fun w _ ↦ by rw [hhalf w, one_pow]
  have hlhs : mulHeight₁ (((1 : ℚ) / 2 : ℚ) : K) = 2 ^ finrank ℚ K := by
    rw [show (((1 : ℚ) / 2 : ℚ) : K) = (((2 : ℚ) : K))⁻¹ by push_cast; ring, mulHeight₁_inv,
      mulHeight₁_eq_of_mem_integer _ h2, finprod_mem_empty, mul_one]
    calc (∏ w : InfinitePlace K, max (w (((2 : ℚ) : K))) 1 ^ w.mult)
        = ∏ w : InfinitePlace K, (2 : ℝ) ^ w.mult :=
          Finset.prod_congr rfl fun w _ ↦ by rw [htwo w]
      _ = 2 ^ ∑ w : InfinitePlace K, w.mult := Finset.prod_pow_eq_pow_sum _ _ _
      _ = 2 ^ finrank ℚ K := by rw [← totalWeight_eq_sum_mult, totalWeight_eq_finrank]
  rw [hlhs, hrhs]
  exact (one_lt_pow₀ (one_lt_two (α := ℝ)) hd.ne').ne'

end Examples

end Scope4
