import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.CombinedWeightedOrderAndFinitePlaceIdeal
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.FinitePlaceValues
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.PlacesOverFinite
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Ring.GeomSum

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.SIntegerApproximation
section

open NumberField.mixedEmbedding

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

namespace FinitePlace

theorem exists_apply_add_le_one (v₀ : FinitePlace K) (γ : K) :
    ∃ ξ : K, v₀ (ξ + γ) ≤ 1 ∧ ∀ w : FinitePlace K, w ≠ v₀ → w ξ ≤ 1 := by
  classical
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact ⟨0, by simp, fun w _ ↦ by simp⟩
  set T : Finset (FinitePlace K) := (FinitePlace.hasFiniteMulSupport hγ).toFinset.erase v₀
    with hT
  obtain ⟨s, hs₀, hsT⟩ := exists_apply_eq_one_forall_apply_le v₀ T (Finset.notMem_erase v₀ _)
    (ε := fun w ↦ (w γ)⁻¹) fun w _ ↦ inv_pos.2 ((pos_iff).2 hγ)
  have hsnot : s ∉ v₀.maximalIdeal.asIdeal := by
    rw [← FinitePlace.mk_eq_one_iff_notMem, ← apply_eq_mk_maximalIdeal]
    exact hs₀
  obtain ⟨a, p, hp, hap⟩ := v₀.maximalIdeal.isMaximal.exists_inv hsnot
  have hpv : v₀ (p : K) < 1 := by
    rw [apply_eq_mk_maximalIdeal]
    exact (FinitePlace.mk_lt_one_iff_mem _ _).2 hp
  have hγpos : 0 < v₀ γ := (pos_iff).2 hγ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hγpos) hpv
  set e : 𝓞 K := s * (a * ∑ i ∈ Finset.range N, p ^ i) with he
  have he1 : 1 - e = p ^ N := by
    rw [he, ← mul_assoc, mul_comm s a, show a * s = 1 - p by linear_combination hap,
      mul_neg_geom_sum]
    ring
  refine ⟨-(γ * e), ?_, fun w hw ↦ ?_⟩
  · have : -(γ * (e : K)) + γ = γ * ((p : K) ^ N) := by
      have := congrArg (fun z : 𝓞 K ↦ (z : K)) he1
      push_cast at this
      rw [← this]; ring
    rw [this, map_mul, map_pow]
    calc v₀ γ * v₀ (p : K) ^ N ≤ v₀ γ * (v₀ γ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hγpos.ne'
  · rw [FinitePlace.coe_apply, AbsoluteValue.map_neg, ← FinitePlace.coe_apply, map_mul, he]
    push_cast
    rw [map_mul]
    have hint : w ((a : K) * ∑ i ∈ Finset.range N, (p : K) ^ i) ≤ 1 := by
      have := apply_le_one w (a * ∑ i ∈ Finset.range N, p ^ i)
      push_cast at this
      exact this
    by_cases hwT : w ∈ T
    · have := hsT w hwT
      calc w γ * (w (s : K) * w ((a : K) * ∑ i ∈ Finset.range N, (p : K) ^ i))
          ≤ w γ * ((w γ)⁻¹ * 1) := by gcongr
        _ = 1 := by rw [mul_one, mul_inv_cancel₀ ((pos_iff).2 hγ).ne']
    · have hw1 : w γ = 1 := by
        by_contra h
        exact hwT (Finset.mem_erase.2 ⟨hw, (Set.Finite.mem_toFinset _).2 h⟩)
      rw [hw1, one_mul]
      calc w (s : K) * w ((a : K) * ∑ i ∈ Finset.range N, (p : K) ^ i) ≤ 1 * 1 := by
            gcongr
            exact apply_le_one w s
        _ = 1 := one_mul 1

theorem exists_forall_apply_add_le_one (Sfin : Finset (FinitePlace K)) (γ : FinitePlace K → K) :
    ∃ ξ : K, (∀ v : FinitePlace K, v ∉ Sfin → v ξ ≤ 1) ∧ ∀ v ∈ Sfin, v (ξ + γ v) ≤ 1 := by
  classical
  choose ξ hξ using fun v : FinitePlace K ↦ exists_apply_add_le_one v (γ v)
  refine ⟨∑ u ∈ Sfin, ξ u, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · exact apply_sum_le_of_forall_le v zero_le_one fun u hu ↦
      (hξ u).2 v fun h ↦ hv (h ▸ hu)
  · rw [← Finset.add_sum_erase Sfin ξ hv, add_right_comm]
    refine (v.add_le _ _).trans (max_le (hξ v).1 ?_)
    exact apply_sum_le_of_forall_le v zero_le_one fun u hu ↦
      (hξ u).2 v (Finset.ne_of_mem_erase hu).symm

end FinitePlace

namespace mixedEmbedding

open scoped Classical in

theorem normAtPlace_le_norm (w : InfinitePlace K) (z : mixedSpace K) :
    normAtPlace w z ≤ ‖z‖ := by
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w ↦ normAtPlace w z) (Finset.mem_univ w)

end mixedEmbedding

theorem exists_integer_forall_infinitePlace_add_le :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : InfinitePlace K → K, ∃ a : 𝓞 K, ∀ w : InfinitePlace K,
      w ((a : K) + t w) ≤ A := by
  classical
  refine ⟨∑ i, ‖latticeBasis K i‖, Finset.sum_nonneg fun i _ ↦ norm_nonneg _, fun t ↦ ?_⟩
  let z : mixedSpace K := (fun w ↦ (mixedEmbedding K (t w.1)).1 w,
    fun w ↦ (mixedEmbedding K (t w.1)).2 w)
  have hfl := (mem_span_latticeBasis K).1 (ZSpan.floor (latticeBasis K) z).2
  obtain ⟨a, ha⟩ := hfl
  refine ⟨-a, fun w ↦ ?_⟩
  have hz : normAtPlace w (z - mixedEmbedding K (a : K)) = w ((-a : 𝓞 K) + t w) := by
    have h' : ((-a : 𝓞 K) : K) + t w = t w - a := by push_cast; ring
    rw [h', ← normAtPlace_apply, map_sub (mixedEmbedding K)]
    rcases w.isReal_or_isComplex with hw | hw
    · rw [normAtPlace_apply_of_isReal hw, normAtPlace_apply_of_isReal hw]
      rfl
    · rw [normAtPlace_apply_of_isComplex hw, normAtPlace_apply_of_isComplex hw]
      rfl
  have hfr : z - mixedEmbedding K (a : K) = ZSpan.fract (latticeBasis K) z := by
    rw [ZSpan.fract_apply, ← ha]
    rfl
  rw [← hz, hfr]
  exact (normAtPlace_le_norm w _).trans (ZSpan.norm_fract_le _ _)

theorem exists_forall_apply_add_le :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (Sfin : Finset (FinitePlace K)) (γ : AbsoluteValue K ℝ → K),
      ∃ ξ : K, (∀ v : FinitePlace K, v ∉ Sfin → v ξ ≤ 1) ∧ (∀ v ∈ Sfin, v (ξ + γ v.1) ≤ 1) ∧
        ∀ w : InfinitePlace K, w (ξ + γ w.1) ≤ A := by
  obtain ⟨A, hA, hInf⟩ := exists_integer_forall_infinitePlace_add_le (K := K)
  refine ⟨A, hA, fun Sfin γ ↦ ?_⟩
  obtain ⟨ξ₀, hξ₀, hξ₀S⟩ := FinitePlace.exists_forall_apply_add_le_one Sfin fun v ↦ γ v.1
  obtain ⟨a, ha⟩ := hInf fun w ↦ ξ₀ + γ w.1
  refine ⟨ξ₀ + a, fun v hv ↦ ?_, fun v hv ↦ ?_, fun w ↦ ?_⟩
  · exact (v.add_le _ _).trans (max_le (hξ₀ v hv) (FinitePlace.apply_le_one v a))
  · rw [add_right_comm]
    exact (v.add_le _ _).trans (max_le (hξ₀S v hv) (FinitePlace.apply_le_one v a))
  · convert ha w using 2
    ring

end NumberField
