import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.PlacesOver
import Mathlib.NumberTheory.NumberField.Completion.Ramification
import Mathlib.RingTheory.RamificationInertia.Basic

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.LocalExtension
section

open IsDedekindDomain NumberField Module

namespace NumberField.FinitePlace

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

protected abbrev LiesOver (w : FinitePlace F) (v : FinitePlace K) : Prop :=
  w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal

variable (K) in

noncomputable def localDegree (w : FinitePlace F) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)

theorem localDegree_pos (w : FinitePlace F) : 0 < w.localDegree K :=
  Nat.mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 K))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K))

theorem apply_algebraMap (w : FinitePlace F) (v : FinitePlace K) [w.LiesOver v] (y : K) :
    w (algebraMap K F y) = v y ^ w.localDegree K := by
  conv_lhs => rw [← w.mk_maximalIdeal]
  rw [FinitePlace.mk_algebraMap v.maximalIdeal w.maximalIdeal y, v.mk_maximalIdeal]
  rfl

variable (F) in

def placesOver (v : FinitePlace K) : Set (FinitePlace F) := {w | w.LiesOver v}

theorem mem_placesOver {v : FinitePlace K} {w : FinitePlace F} :
    w ∈ placesOver F v ↔ w.LiesOver v := Iff.rfl

variable (F) in

theorem finite_placesOver (v : FinitePlace K) : (placesOver F v).Finite := by
  refine Set.Finite.subset
    ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 F) v.maximalIdeal.asIdeal).preimage
      (Function.Injective.injOn
        (HeightOneSpectrum.asIdeal_injective.comp FinitePlace.maximalIdeal_injective))) ?_
  exact fun w hw => ⟨w.maximalIdeal.isPrime, hw⟩

variable (F) in

noncomputable def placesOverFinset (v : FinitePlace K) : Finset (FinitePlace F) :=
  (finite_placesOver F v).toFinset

@[simp] theorem mem_placesOverFinset {v : FinitePlace K} {w : FinitePlace F} :
    w ∈ placesOverFinset F v ↔ w.LiesOver v := by
  rw [placesOverFinset, Set.Finite.mem_toFinset, mem_placesOver]

variable (F) in

theorem nonempty_placesOver (v : FinitePlace K) : (placesOver F v).Nonempty := by
  obtain ⟨Q, hQprime, hQover⟩ := Ideal.nonempty_primesOver (S := 𝓞 F) v.maximalIdeal.asIdeal
  have hQ : Q ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver v.maximalIdeal.ne_bot ⟨hQprime, hQover⟩
  refine ⟨FinitePlace.mk ⟨Q, hQprime, hQ⟩, ?_⟩
  change (FinitePlace.mk _).maximalIdeal.asIdeal.LiesOver _
  rw [FinitePlace.maximalIdeal_mk]
  exact hQover

theorem liesOver_val_iff_localDegree_eq_one (w : FinitePlace F) (v : FinitePlace K)
    [w.LiesOver v] : w.1.LiesOver v.1 ↔ w.localDegree K = 1 := by
  constructor
  · intro hlo
    obtain ⟨z, hzmem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
    have hzK0 : ((z : 𝓞 K) : K) ≠ 0 := fun hh => hz0 (by exact_mod_cast hh)
    have hb0 : 0 < v ((z : 𝓞 K) : K) := FinitePlace.pos_iff.mpr hzK0
    have hb1 : v ((z : 𝓞 K) : K) < 1 := by
      rw [← v.mk_maximalIdeal]
      exact (FinitePlace.mk_lt_one_iff_mem _ z).mpr hzmem
    have hres : w (algebraMap K F ((z : 𝓞 K) : K)) = v ((z : 𝓞 K) : K) :=
      AbsoluteValue.apply_algebraMap_of_liesOver (v := v.1) w.1 _
    rw [apply_algebraMap w v] at hres
    by_contra hne
    have hlt : v ((z : 𝓞 K) : K) ^ w.localDegree K < v ((z : 𝓞 K) : K) ^ 1 :=
      pow_lt_pow_right_of_lt_one₀ hb0 hb1 (by have := w.localDegree_pos (K := K); omega)
    rw [hres, pow_one] at hlt
    exact lt_irrefl _ hlt
  · intro h
    refine ⟨AbsoluteValue.ext fun y => ?_⟩
    change w (algebraMap K F y) = v y
    rw [apply_algebraMap w v, h, pow_one]

theorem sum_localDegree (v : FinitePlace K) :
    ∑ w ∈ placesOverFinset F v, w.localDegree K = finrank K F := by
  have : Fintype (v.maximalIdeal.asIdeal.primesOver (𝓞 F)) :=
    (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 F) v.maximalIdeal.asIdeal).fintype
  have : v.maximalIdeal.asIdeal.IsPrime := v.maximalIdeal.isPrime
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 F) F,
    ← Ideal.sum_ramification_inertia_eq_finrank v.maximalIdeal.asIdeal (𝓞 F)]
  refine Finset.sum_bij (fun w hw => (⟨w.maximalIdeal.asIdeal,
      w.maximalIdeal.isPrime, mem_placesOverFinset.mp hw⟩ :
      v.maximalIdeal.asIdeal.primesOver (𝓞 F)))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro w₁ h₁ w₂ h₂ h
    exact FinitePlace.maximalIdeal_injective
      (HeightOneSpectrum.asIdeal_injective (congrArg Subtype.val h))
  · intro q _
    have hq : (q : Ideal (𝓞 F)) ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver v.maximalIdeal.ne_bot q.2
    refine ⟨FinitePlace.mk ⟨(q : Ideal (𝓞 F)), q.2.1, hq⟩, ?_, ?_⟩
    · rw [mem_placesOverFinset]
      change (FinitePlace.mk _).maximalIdeal.asIdeal.LiesOver _
      rw [FinitePlace.maximalIdeal_mk]
      exact q.2.2
    · refine Subtype.ext ?_
      change (FinitePlace.mk _).maximalIdeal.asIdeal = _
      rw [FinitePlace.maximalIdeal_mk]
  · intro w hw
    rfl

theorem prod_apply_algebraMap (v : FinitePlace K) (y : K) :
    ∏ w ∈ placesOverFinset F v, w (algebraMap K F y) = v y ^ finrank K F := by
  rw [Finset.prod_congr rfl (fun w hw => by
      have : w.LiesOver v := mem_placesOverFinset.mp hw
      exact apply_algebraMap w v y), Finset.prod_pow_eq_pow_sum, sum_localDegree]

end NumberField.FinitePlace

namespace NumberField.InfinitePlace

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

variable (F) in
omit [NumberField K] in

theorem finite_placesOver (v : InfinitePlace K) : (placesOver F v).Finite := Set.toFinite _

variable (F) in

noncomputable def placesOverFinset (v : InfinitePlace K) : Finset (InfinitePlace F) :=
  (finite_placesOver F v).toFinset

omit [NumberField K] in
@[simp] theorem mem_placesOverFinset {v : InfinitePlace K} {w : InfinitePlace F} :
    w ∈ placesOverFinset F v ↔ w.LiesOver v := by
  rw [placesOverFinset, Set.Finite.mem_toFinset]
  exact Iff.rfl

theorem sum_mult (v : InfinitePlace K) :
    ∑ w ∈ placesOverFinset F v, w.mult = v.mult * finrank K F := by
  classical
  have hset : placesOverFinset F v = (placesOver F v).toFinset := by
    ext w
    rw [mem_placesOverFinset, Set.mem_toFinset]
    exact Iff.rfl
  rw [hset, ← sum_inertiaDeg_eq_finrank K F v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have : w.LiesOver v := by rw [Set.mem_toFinset] at hw; exact hw
  letI := AbsoluteValue.Completion.algebraOfLiesOver v.1 w.1
  rw [inertiaDeg_eq_finrank, mult_mul_finrank]

theorem prod_apply_algebraMap_pow_mult (v : InfinitePlace K) (y : K) :
    ∏ w ∈ placesOverFinset F v, w (algebraMap K F y) ^ w.mult
      = (v y ^ v.mult) ^ finrank K F := by
  rw [Finset.prod_congr rfl (fun w hw => by
      have : w.LiesOver v := mem_placesOverFinset.mp hw
      rw [comp_of_comap_eq (LiesOver.comap_eq w v) y]),
    Finset.prod_pow_eq_pow_sum, sum_mult, pow_mul]

end NumberField.InfinitePlace

section Examples

open NumberField.FinitePlace NumberField.InfinitePlace

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

example (v : FinitePlace K) : ∑ w ∈ placesOverFinset K v, w.localDegree K = 1 := by
  rw [sum_localDegree, Module.finrank_self]

example (w : FinitePlace F) (v : FinitePlace K) [w.LiesOver v] (h : w.localDegree K ≠ 1) :
    ¬ w.1.LiesOver v.1 := fun hlo => h ((liesOver_val_iff_localDegree_eq_one w v).mp hlo)

example (v : InfinitePlace K) (hv : v.IsComplex) (y : K) :
    ∏ w ∈ placesOverFinset F v, w (algebraMap K F y) ^ w.mult = v y ^ (2 * Module.finrank K F) := by
  rw [prod_apply_algebraMap_pow_mult, hv.mult_eq_two, pow_mul]

example (v : FinitePlace K) : (placesOverFinset F v).card ≤ Module.finrank K F := by
  rw [← sum_localDegree (F := F) v]
  simpa using Finset.card_nsmul_le_sum (placesOverFinset F v) (fun w => w.localDegree K) 1
    (fun w _ => w.localDegree_pos)

end Examples
