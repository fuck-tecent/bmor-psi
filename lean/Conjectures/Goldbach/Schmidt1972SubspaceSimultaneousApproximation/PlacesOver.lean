import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.PlacesOverFinite
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.CombinedExtractionAndPlacesOverInfinite
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.QuasiFinite.Basic

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.PlacesOver
section

open IsDedekindDomain NumberField

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

theorem finite_setOf_liesOver_infinitePlace (v : InfinitePlace K) :
    {w : AbsoluteValue F ℝ | w.LiesOver v.1}.Finite := by
  refine Set.Finite.subset (Set.finite_range (fun w' : InfinitePlace F => w'.1)) ?_
  intro w hw
  have : w.LiesOver v.1 := hw
  obtain ⟨w', hw'⟩ := exists_infinitePlace_eq_of_liesOver v w
  exact ⟨w', hw'⟩

theorem finite_setOf_liesOver_finitePlace (v : FinitePlace K) :
    {w : AbsoluteValue F ℝ | w.LiesOver v.1}.Finite := by
  have hexp : ∀ P : HeightOneSpectrum (𝓞 F),
      (0 : ℝ) < (((P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ))⁻¹ := by
    intro P
    refine inv_pos.mpr ?_
    exact_mod_cast Nat.mul_pos (P.asIdeal.ramificationIdx_pos (𝓞 K))
      (P.asIdeal.inertiaDeg_pos (𝓞 K))
  set Φ : HeightOneSpectrum (𝓞 F) → AbsoluteValue F ℝ := fun P =>
    AbsoluteValue.nonarchRpow (FinitePlace.isNonarchimedean_mk P) (hexp P) with hΦ
  set S : Set (HeightOneSpectrum (𝓞 F)) :=
    {P | P.asIdeal.LiesOver v.maximalIdeal.asIdeal} with hS
  have hSfin : S.Finite := by
    refine Set.Finite.subset
      ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 F) v.maximalIdeal.asIdeal).preimage
        (Function.Injective.injOn HeightOneSpectrum.asIdeal_injective)) ?_
    exact fun P hP => ⟨P.isPrime, hP⟩
  refine Set.Finite.subset (hSfin.image Φ) ?_
  intro w hw
  have : w.LiesOver v.1 := hw
  obtain ⟨P, hover, hPt⟩ := exists_finitePlace_rpow_inv_eq_of_liesOver (K := K) v w
  exact ⟨P, hover, (AbsoluteValue.ext fun y => (hPt y).symm)⟩

theorem finite_nonempty_setOf_liesOver (v : AbsoluteValue K ℝ)
    (hv : IsInfinitePlace v ∨ IsFinitePlace v) :
    {w : AbsoluteValue F ℝ | w.LiesOver v}.Finite ∧
      {w : AbsoluteValue F ℝ | w.LiesOver v}.Nonempty := by
  rcases hv with h | h
  · obtain ⟨v', rfl⟩ := (isInfinitePlace_iff v).mp h
    refine ⟨finite_setOf_liesOver_infinitePlace v', ?_⟩
    obtain ⟨w, hw⟩ := exists_liesOver_infinitePlace (F := F) v'
    exact ⟨w.1, hw⟩
  · obtain ⟨v', rfl⟩ := (isFinitePlace_iff v).mp h
    exact ⟨finite_setOf_liesOver_finitePlace v', exists_liesOver_finitePlace (F := F) v'⟩

theorem InfinitePlace.val_ne_finitePlace_val (v : InfinitePlace K) (u : FinitePlace K) :
    v.1 ≠ u.1 := by
  intro hcon
  have h1 : v.1 (((2 : ℕ) : K)) = 2 := by
    rw [← NumberField.InfinitePlace.coe_apply, NumberField.InfinitePlace.map_natCast]
    norm_num
  have h2 : u.1 (((2 : ℕ) : K)) ≤ 1 := by
    rw [← NumberField.FinitePlace.coe_apply,
      show (((2 : ℕ) : K)) = (((2 : ℤ) : K)) by push_cast; ring]
    exact NumberField.FinitePlace.apply_intCast_le_one u 2
  rw [hcon] at h1
  linarith

theorem isNonarchimedean_iff_isFinitePlace (v : AbsoluteValue K ℝ)
    (hv : IsInfinitePlace v ∨ IsFinitePlace v) (w : AbsoluteValue F ℝ) [w.LiesOver v] :
    IsNonarchimedean (w : F → ℝ) ↔ IsFinitePlace v := by
  refine ⟨fun hna => ?_, fun h => ?_⟩
  · rcases hv with h | h
    · exfalso
      obtain ⟨v', rfl⟩ := (isInfinitePlace_iff v).mp h
      obtain ⟨φ, hφ⟩ := isInfinitePlace_of_liesOver v' w
      have h2 : w ((1 : F) + 1) = 2 := by
        rw [← hφ, place_apply]
        rw [show ((1 : F) + 1) = ((2 : ℕ) : F) by push_cast; ring, map_natCast]
        norm_num
      have h1 : w (1 : F) = 1 := w.map_one
      have := hna (1 : F) 1
      rw [h2, h1] at this
      norm_num at this
    · exact h
  · obtain ⟨v', rfl⟩ := (isFinitePlace_iff v).mp h
    exact isNonarchimedean_of_liesOver_finitePlace v' w

theorem exists_liesOver_of_liesOver {F' : Type*} [Field F'] [NumberField F'] [Algebra F F']
    (v : AbsoluteValue K ℝ) (hv : IsInfinitePlace v ∨ IsFinitePlace v) (w : AbsoluteValue F ℝ)
    [w.LiesOver v] : ∃ w' : AbsoluteValue F' ℝ, w'.LiesOver w := by
  rcases hv with h | h
  · obtain ⟨v', rfl⟩ := (isInfinitePlace_iff v).mp h
    obtain ⟨w'', hw''⟩ := exists_infinitePlace_eq_of_liesOver v' w
    obtain ⟨u, hu⟩ := exists_liesOver_infinitePlace (F := F') w''
    exact ⟨u.1, hw'' ▸ hu⟩
  · obtain ⟨v', rfl⟩ := (isFinitePlace_iff v).mp h
    obtain ⟨P, t, ht, -, hPt⟩ := exists_finitePlace_rpow_eq_of_liesOver (K := K) v' w
    obtain ⟨w', hw'⟩ := exists_apply_algebraMap_eq_mk_rpow (F := F') P ht
    refine ⟨w', ⟨AbsoluteValue.ext fun u => ?_⟩⟩
    rw [show (w'.under F) u = w' (algebraMap F F' u) from rfl, hw' u, ← hPt u]

end NumberField

section Examples

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

example (v w : AbsoluteValue K ℝ) [w.LiesOver v] : w = v := by
  have h := AbsoluteValue.LiesOver.under_eq w v
  refine AbsoluteValue.ext fun x => ?_
  rw [← h]
  rfl

example (v : FinitePlace K) (P : HeightOneSpectrum (𝓞 F))
    [P.asIdeal.LiesOver v.maximalIdeal.asIdeal]
    (h : P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) ≠ 1) :
    ¬ (FinitePlace.mk P).1.LiesOver v.1 := by
  intro hlo
  obtain ⟨z, hzmem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
  have hzK0 : ((z : 𝓞 K) : K) ≠ 0 := fun hh => hz0 (by exact_mod_cast hh)
  have hb0 : 0 < FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) := FinitePlace.pos_iff.mpr hzK0
  have hb1 : FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) < 1 :=
    (FinitePlace.mk_lt_one_iff_mem _ z).mpr hzmem
  have hef : 0 < P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) :=
    Nat.mul_pos (P.asIdeal.ramificationIdx_pos (𝓞 K)) (P.asIdeal.inertiaDeg_pos (𝓞 K))
  have key : FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) ^
      (P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K))
      = FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) := by
    have hloapp : ((FinitePlace.mk P).1) (algebraMap K F ((z : 𝓞 K) : K))
        = v.1 ((z : 𝓞 K) : K) := AbsoluteValue.apply_algebraMap_of_liesOver (v := v.1) _ _
    rw [← FinitePlace.mk_algebraMap v.maximalIdeal P ((z : 𝓞 K) : K),
      FinitePlace.mk_maximalIdeal]
    exact hloapp
  have hlt : FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) ^
      (P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K))
      < FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) ^ 1 :=
    pow_lt_pow_right_of_lt_one₀ hb0 hb1 (by omega)
  rw [key, pow_one] at hlt
  exact lt_irrefl _ hlt

example (v : FinitePlace K) (P : HeightOneSpectrum (𝓞 F))
    [P.asIdeal.LiesOver v.maximalIdeal.asIdeal]
    (h : P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) = 1) :
    (FinitePlace.mk P).1.LiesOver v.1 := by
  refine ⟨AbsoluteValue.ext fun u => ?_⟩
  rw [show ((FinitePlace.mk P).1.under K) u = FinitePlace.mk P (algebraMap K F u) from rfl,
    FinitePlace.mk_algebraMap v.maximalIdeal P u, h, pow_one, FinitePlace.mk_maximalIdeal]
  rfl

example (v : InfinitePlace K) (w : AbsoluteValue F ℝ) [w.LiesOver v.1] : w ((1 : F) + 1) = 2 := by
  obtain ⟨φ, hφ⟩ := isInfinitePlace_of_liesOver v w
  rw [← hφ, place_apply, show ((1 : F) + 1) = ((2 : ℕ) : F) by push_cast; ring, map_natCast]
  norm_num

end Examples
