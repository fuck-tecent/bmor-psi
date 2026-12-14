import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.CombinedWeightedOrderAndFinitePlaceIdeal
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.PlacesOverFinite

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.FinitePlaceValues
section

open Filter IsDedekindDomain

namespace NumberField.FinitePlace

variable {K : Type*} [Field K] [NumberField K]

theorem apply_eq_mk_maximalIdeal (v : FinitePlace K) (x : K) :
    v x = FinitePlace.mk v.maximalIdeal x := by
  rw [FinitePlace.mk_maximalIdeal]

theorem exists_eq_of_forall_apply_le_one {x : K} (hx : ∀ v : FinitePlace K, v x ≤ 1) :
    ∃ z : 𝓞 K, (z : K) = x := by
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x
    fun P ↦ (FinitePlace.mk_le_one_iff P x).1 (hx _)
  exact ⟨z, hz⟩

private theorem exists_pow_le {t : K} {T : Finset (FinitePlace K)} (ht : ∀ v ∈ T, v t < 1)
    {ε : FinitePlace K → ℝ} (hε : ∀ v ∈ T, 0 < ε v) : ∃ m : ℕ, ∀ v ∈ T, v (t ^ m) ≤ ε v := by
  have h : ∀ v ∈ T, ∀ᶠ m : ℕ in atTop, v (t ^ m) ≤ ε v := by
    intro v hv
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg v t) (ht v hv)
    filter_upwards [this.eventually (ge_mem_nhds (hε v hv))] with m hm
    rwa [map_pow]
  exact ((eventually_all_finset T).2 h).exists

theorem exists_apply_eq_one_forall_apply_lt_one (v₀ : FinitePlace K) (T : Finset (FinitePlace K))
    (hv₀ : v₀ ∉ T) : ∃ t : 𝓞 K, v₀ (t : K) = 1 ∧ ∀ v ∈ T, v (t : K) < 1 := by
  have hp : ∀ v : FinitePlace K, ∃ p : 𝓞 K, v ≠ v₀ →
      p ∈ v.maximalIdeal.asIdeal ∧ p ∉ v₀.maximalIdeal.asIdeal := by
    intro v
    by_cases hv : v = v₀
    · exact ⟨0, fun h ↦ (h hv).elim⟩
    have hle : ¬ v.maximalIdeal.asIdeal ≤ v₀.maximalIdeal.asIdeal := by
      intro hle
      have := v.maximalIdeal.isMaximal.eq_of_le v₀.maximalIdeal.isPrime.ne_top hle
      exact hv (FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext this))
    obtain ⟨p, hp, hp'⟩ := IsConcreteLE.not_le_iff_exists.1 hle
    exact ⟨p, fun _ ↦ ⟨hp, hp'⟩⟩
  choose p hp using hp
  have hne : ∀ v ∈ T, v ≠ v₀ := fun v hv h ↦ hv₀ (h ▸ hv)
  refine ⟨∏ v ∈ T, p v, ?_, fun v hv ↦ ?_⟩
  · rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_eq_one_iff_notMem]
    have := v₀.maximalIdeal.isPrime
    rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨v, hv, hmem⟩
    exact (hp v (hne v hv)).2 hmem
  · rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_lt_one_iff_mem]
    have := v.maximalIdeal.isPrime
    exact Ideal.IsPrime.prod_mem_iff.2 ⟨v, hv, (hp v (hne v hv)).1⟩

theorem exists_apply_eq_one_forall_apply_le (v₀ : FinitePlace K) (T : Finset (FinitePlace K))
    (hv₀ : v₀ ∉ T) {ε : FinitePlace K → ℝ} (hε : ∀ v ∈ T, 0 < ε v) :
    ∃ s : 𝓞 K, v₀ (s : K) = 1 ∧ ∀ v ∈ T, v (s : K) ≤ ε v := by
  obtain ⟨t, ht₀, ht⟩ := exists_apply_eq_one_forall_apply_lt_one v₀ T hv₀
  obtain ⟨m, hm⟩ := exists_pow_le ht hε
  exact ⟨t ^ m, by push_cast; rw [map_pow, ht₀, one_pow],
    fun v hv ↦ by push_cast; exact hm v hv⟩

theorem exists_ne_zero_forall_apply_le (T : Finset (FinitePlace K)) {ε : FinitePlace K → ℝ}
    (hε : ∀ v ∈ T, 0 < ε v) : ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ v ∈ T, v (d : K) ≤ ε v := by
  have hp : ∀ v : FinitePlace K, ∃ p : 𝓞 K, p ∈ v.maximalIdeal.asIdeal ∧ p ≠ 0 :=
    fun v ↦ Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
  choose p hp hp0 using hp
  have ht : ∀ v ∈ T, v ((∏ w ∈ T, p w : 𝓞 K) : K) < 1 := by
    intro v hv
    rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_lt_one_iff_mem]
    have := v.maximalIdeal.isPrime
    exact Ideal.IsPrime.prod_mem_iff.2 ⟨v, hv, hp v⟩
  obtain ⟨m, hm⟩ := exists_pow_le ht hε
  refine ⟨(∏ w ∈ T, p w) ^ m, pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun w _ ↦ hp0 w),
    fun v hv ↦ ?_⟩
  have := hm v hv
  push_cast at this ⊢
  exact this

theorem apply_sum_le_of_forall_le (v : FinitePlace K) {α : Type*} {s : Finset α} {f : α → K} {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ a ∈ s, v (f a) ≤ R) : v (∑ a ∈ s, f a) ≤ R :=
  Finset.sum_induction f (fun y ↦ v y ≤ R) (fun a b ha hb ↦ (v.add_le a b).trans (max_le ha hb))
    (by simpa using hR) h

theorem apply_le_iSup_of_mem_span (v : FinitePlace K) {m : ℕ} (g : Fin m → 𝓞 K) {t : 𝓞 K}
    (ht : t ∈ Ideal.span (Set.range g)) : v (t : K) ≤ ⨆ k, v (g k : K) := by
  obtain ⟨r, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 ht
  have hbdd : BddAbove (Set.range fun k ↦ v (g k : K)) := Set.finite_range _ |>.bddAbove
  have h0 : 0 ≤ ⨆ k, v (g k : K) := Real.iSup_nonneg fun k ↦ apply_nonneg _ _
  push_cast
  refine apply_sum_le_of_forall_le v h0 fun k _ ↦ ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left (apply_nonneg _ _) (apply_le_one v (r k))).trans
    (le_ciSup hbdd k)

theorem one_lt_absNorm (v : FinitePlace K) :
    (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

theorem exists_apply_eq_zpow (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    ∃ k : ℤ, v x = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ k := by
  rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def,
    WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).2 hx)]
  exact ⟨_, by push_cast; rfl⟩

theorem zpow_mem_range (v : FinitePlace K) (k : ℤ) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ k ∈ Set.range v := by
  obtain ⟨π, hπ⟩ := v.maximalIdeal.valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.zero_ne_coe hπ
  have hv : v π = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-1 : ℤ) := by
    rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_apply, FinitePlace.norm_embedding,
      HeightOneSpectrum.adicAbv_def,
      WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).2 hπ0)]
    rw [hπ, WithZero.log_exp]
    push_cast
    rfl
  refine ⟨π ^ (-k), ?_⟩
  rw [map_zpow₀, hv, ← zpow_mul]
  simp

noncomputable def floorValue (v : FinitePlace K) (r : ℝ) : ℝ :=
  (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
    ⌊Real.logb (Ideal.absNorm v.maximalIdeal.asIdeal) r⌋

theorem floorValue_pos (v : FinitePlace K) (r : ℝ) : 0 < v.floorValue r :=
  zpow_pos (zero_lt_one.trans v.one_lt_absNorm) _

theorem floorValue_le (v : FinitePlace K) {r : ℝ} (hr : 0 < r) : v.floorValue r ≤ r := by
  have hN := v.one_lt_absNorm
  unfold floorValue
  rw [← Real.rpow_intCast]
  calc _ ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
        Real.logb (Ideal.absNorm v.maximalIdeal.asIdeal) r :=
        Real.rpow_le_rpow_of_exponent_le hN.le (Int.floor_le _)
    _ = r := Real.rpow_logb (by linarith) hN.ne' hr

theorem lt_mul_floorValue (v : FinitePlace K) {r : ℝ} (hr : 0 < r) :
    r < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) * v.floorValue r := by
  have hN := v.one_lt_absNorm
  unfold floorValue
  rw [← zpow_one_add₀ (by linarith), ← Real.rpow_intCast]
  calc r = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
        Real.logb (Ideal.absNorm v.maximalIdeal.asIdeal) r :=
        (Real.rpow_logb (by linarith) hN.ne' hr).symm
    _ < _ := by
        refine Real.rpow_lt_rpow_of_exponent_lt hN ?_
        push_cast
        linarith [Int.lt_floor_add_one (Real.logb (Ideal.absNorm v.maximalIdeal.asIdeal) r)]

theorem exists_apply_eq_floorValue (v : FinitePlace K) (r : ℝ) :
    ∃ x : K, v x = v.floorValue r :=
  v.zpow_mem_range _

theorem apply_le_floorValue (v : FinitePlace K) {r : ℝ} {x : K} (hx : v x ≤ r) :
    v x ≤ v.floorValue r := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [map_zero]; exact (v.floorValue_pos r).le
  have hN := v.one_lt_absNorm
  obtain ⟨k, hk⟩ := v.exists_apply_eq_zpow hx0
  rw [hk] at hx ⊢
  unfold floorValue
  refine zpow_le_zpow_right₀ hN.le (Int.le_floor.2 ?_)
  rw [Real.le_logb_iff_rpow_le hN (lt_of_lt_of_le (zpow_pos (by linarith) k) hx),
    Real.rpow_intCast]
  exact hx

theorem apply_det_le_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (v : FinitePlace K)
    (N : Matrix ι ι K) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (h : ∀ i k, v (N i k) ≤ r i) :
    v N.det ≤ ∏ i, r i := by
  rw [Matrix.det_apply]
  refine apply_sum_le_of_forall_le v (Finset.prod_nonneg fun i _ ↦ hr i) fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, map_mul]
  have hs : v ((σ.sign : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  rw [hs, one_mul, map_prod, ← Equiv.prod_comp σ r]
  exact Finset.prod_le_prod₀ (fun i _ ↦ apply_nonneg _ _) fun i _ ↦ h (σ i) i

end NumberField.FinitePlace
