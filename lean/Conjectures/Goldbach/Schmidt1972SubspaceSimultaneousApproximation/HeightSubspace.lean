import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightAbsolute
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightArakelov
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightPlucker

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.Subspace
section

open Module

namespace Set.powersetCard

theorem subsingleton_iff {α : Type*} [Finite α] {n : ℕ} :
    Subsingleton (Set.powersetCard α n) ↔ n = 0 ∨ Nat.card α ≤ n := by
  rw [← not_nontrivial_iff_subsingleton, nontrivial_iff]
  omega

end Set.powersetCard

namespace Projectivization

variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Finite ι]

@[simp]
theorem mulHeight_eq_one_of_subsingleton [Subsingleton ι] (x : Projectivization K (ι → K)) :
    mulHeight x = 1 := by
  rw [← x.mk_rep, mulHeight_mk]
  exact Height.mulHeight_eq_one_of_subsingleton _

@[simp]
theorem logHeight_eq_zero_of_subsingleton [Subsingleton ι] (x : Projectivization K (ι → K)) :
    logHeight x = 0 := by
  simp [logHeight_eq_log_mulHeight]

end Projectivization

namespace Submodule

open exteriorPower

section Degenerate

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {V : Submodule K (ι → K)}

private lemma subsingleton_powersetCard_finrank
    (h : finrank K V = 0 ∨ Fintype.card ι ≤ finrank K V) :
    Subsingleton (Set.powersetCard ι (finrank K V)) :=
  Set.powersetCard.subsingleton_iff.2 (by rwa [Nat.card_eq_fintype_card])

end Degenerate

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}
  {V : Submodule K (ι → K)}

section Relative

variable [Height.AdmissibleAbsValues K]

noncomputable def mulHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.mulHeight (V.pluckerPoint rfl)

noncomputable def logHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.logHeight (V.pluckerPoint rfl)

theorem mulHeight_eq_mulHeight_pluckerPoint (hV : finrank K V = k) :
    V.mulHeight = Projectivization.mulHeight (V.pluckerPoint hV) := by
  subst hV
  rfl

theorem logHeight_eq_logHeight_pluckerPoint (hV : finrank K V = k) :
    V.logHeight = Projectivization.logHeight (V.pluckerPoint hV) := by
  subst hV
  rfl

theorem logHeight_eq_log_mulHeight (V : Submodule K (ι → K)) :
    V.logHeight = Real.log V.mulHeight :=
  Projectivization.logHeight_eq_log_mulHeight _

theorem one_le_mulHeight (V : Submodule K (ι → K)) : 1 ≤ V.mulHeight :=
  Projectivization.one_le_mulHeight _

theorem mulHeight_pos (V : Submodule K (ι → K)) : 0 < V.mulHeight :=
  Projectivization.mulHeight_pos _

theorem mulHeight_ne_zero (V : Submodule K (ι → K)) : V.mulHeight ≠ 0 :=
  Projectivization.mulHeight_ne_zero _

theorem logHeight_nonneg (V : Submodule K (ι → K)) : 0 ≤ V.logHeight :=
  Projectivization.logHeight_nonneg _

@[simp]
theorem mulHeight_bot : (⊥ : Submodule K (ι → K)).mulHeight = 1 :=
  have := subsingleton_powersetCard_finrank (.inl (finrank_bot K (ι → K)))
  Projectivization.mulHeight_eq_one_of_subsingleton _

@[simp]
theorem logHeight_bot : (⊥ : Submodule K (ι → K)).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_bot, Real.log_one]

@[simp]
theorem mulHeight_top : (⊤ : Submodule K (ι → K)).mulHeight = 1 :=
  have := subsingleton_powersetCard_finrank (V := (⊤ : Submodule K (ι → K)))
    (.inr (by rw [finrank_top, finrank_fintype_fun_eq_card]))
  Projectivization.mulHeight_eq_one_of_subsingleton _

@[simp]
theorem logHeight_top : (⊤ : Submodule K (ι → K)).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_top, Real.log_one]

theorem mulHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).mulHeight = Height.mulHeight x := by
  have hV : finrank K (span K {x} : Submodule K (ι → K)) = 1 := finrank_span_singleton hx
  rw [mulHeight_eq_mulHeight_pluckerPoint hV, pluckerPoint_span_singleton hx hV,
    Projectivization.mulHeight_mk,
    ← Height.mulHeight_comp_equiv Set.powersetCard.ofSingleton (plucker 1 ![x]), plucker_one_comp]

theorem logHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).logHeight = Height.logHeight x := by
  rw [logHeight_eq_log_mulHeight, mulHeight_span_singleton hx,
    Height.logHeight_eq_log_mulHeight]

theorem mulHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).mulHeight = Height.mulHeight (plucker k v) := by
  have hV : finrank K (span K (Set.range v)) = k :=
    (finrank_span_eq_card hv).trans (Fintype.card_fin k)
  rw [mulHeight_eq_mulHeight_pluckerPoint hV, pluckerPoint_span_range hv hV,
    Projectivization.mulHeight_mk]

theorem logHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).logHeight = Height.logHeight (plucker k v) := by
  rw [logHeight_eq_log_mulHeight, mulHeight_span_range hv, Height.logHeight_eq_log_mulHeight]

end Relative

section Arakelov

variable [NumberField K]

noncomputable def arakelovMulHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.arakelovMulHeight (V.pluckerPoint rfl)

noncomputable def arakelovLogHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.arakelovLogHeight (V.pluckerPoint rfl)

theorem arakelovMulHeight_eq_arakelovMulHeight_pluckerPoint (hV : finrank K V = k) :
    V.arakelovMulHeight = Projectivization.arakelovMulHeight (V.pluckerPoint hV) := by
  subst hV
  rfl

theorem arakelovLogHeight_eq_arakelovLogHeight_pluckerPoint (hV : finrank K V = k) :
    V.arakelovLogHeight = Projectivization.arakelovLogHeight (V.pluckerPoint hV) := by
  subst hV
  rfl

theorem arakelovLogHeight_eq_log_arakelovMulHeight (V : Submodule K (ι → K)) :
    V.arakelovLogHeight = Real.log V.arakelovMulHeight :=
  Projectivization.arakelovLogHeight_eq_log_arakelovMulHeight _

theorem one_le_arakelovMulHeight (V : Submodule K (ι → K)) : 1 ≤ V.arakelovMulHeight :=
  Projectivization.one_le_arakelovMulHeight _

theorem arakelovMulHeight_pos (V : Submodule K (ι → K)) : 0 < V.arakelovMulHeight :=
  Projectivization.arakelovMulHeight_pos _

theorem arakelovMulHeight_ne_zero (V : Submodule K (ι → K)) : V.arakelovMulHeight ≠ 0 :=
  Projectivization.arakelovMulHeight_ne_zero _

theorem arakelovLogHeight_nonneg (V : Submodule K (ι → K)) : 0 ≤ V.arakelovLogHeight :=
  Projectivization.arakelovLogHeight_nonneg _

@[simp]
theorem arakelovMulHeight_bot : (⊥ : Submodule K (ι → K)).arakelovMulHeight = 1 :=
  have := subsingleton_powersetCard_finrank (.inl (finrank_bot K (ι → K)))
  Projectivization.arakelovMulHeight_eq_one_of_subsingleton _

@[simp]
theorem arakelovLogHeight_bot : (⊥ : Submodule K (ι → K)).arakelovLogHeight = 0 := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_bot, Real.log_one]

@[simp]
theorem arakelovMulHeight_top : (⊤ : Submodule K (ι → K)).arakelovMulHeight = 1 :=
  have := subsingleton_powersetCard_finrank (V := (⊤ : Submodule K (ι → K)))
    (.inr (by rw [finrank_top, finrank_fintype_fun_eq_card]))
  Projectivization.arakelovMulHeight_eq_one_of_subsingleton _

@[simp]
theorem arakelovLogHeight_top : (⊤ : Submodule K (ι → K)).arakelovLogHeight = 0 := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_top, Real.log_one]

theorem arakelovMulHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).arakelovMulHeight = NumberField.arakelovMulHeight x := by
  have hV : finrank K (span K {x} : Submodule K (ι → K)) = 1 := finrank_span_singleton hx
  rw [arakelovMulHeight_eq_arakelovMulHeight_pluckerPoint hV, pluckerPoint_span_singleton hx hV,
    Projectivization.arakelovMulHeight_mk,
    ← NumberField.arakelovMulHeight_comp_equiv Set.powersetCard.ofSingleton (plucker 1 ![x]),
    plucker_one_comp]

theorem arakelovLogHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).arakelovLogHeight = NumberField.arakelovLogHeight x := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_span_singleton hx,
    NumberField.arakelovLogHeight_eq_log_arakelovMulHeight]

theorem arakelovMulHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).arakelovMulHeight = NumberField.arakelovMulHeight (plucker k v) := by
  have hV : finrank K (span K (Set.range v)) = k :=
    (finrank_span_eq_card hv).trans (Fintype.card_fin k)
  rw [arakelovMulHeight_eq_arakelovMulHeight_pluckerPoint hV, pluckerPoint_span_range hv hV,
    Projectivization.arakelovMulHeight_mk]

theorem arakelovLogHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).arakelovLogHeight = NumberField.arakelovLogHeight (plucker k v) := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_span_range hv,
    NumberField.arakelovLogHeight_eq_log_arakelovMulHeight]

theorem mulHeight_le_arakelovMulHeight (V : Submodule K (ι → K)) :
    V.mulHeight ≤ V.arakelovMulHeight := by
  rw [mulHeight_eq_mulHeight_pluckerPoint (k := finrank K V) rfl,
    arakelovMulHeight_eq_arakelovMulHeight_pluckerPoint (k := finrank K V) rfl]
  exact Projectivization.mulHeight_le_arakelovMulHeight _

theorem logHeight_le_arakelovLogHeight (V : Submodule K (ι → K)) :
    V.logHeight ≤ V.arakelovLogHeight := by
  rw [logHeight_eq_log_mulHeight, arakelovLogHeight_eq_log_arakelovMulHeight]
  exact Real.log_le_log (mulHeight_pos V) (mulHeight_le_arakelovMulHeight V)

end Arakelov

section Absolute

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

noncomputable def absMulHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.absMulHeight (V.pluckerPoint rfl)

noncomputable def absLogHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.absLogHeight (V.pluckerPoint rfl)

theorem absMulHeight_eq_absMulHeight_pluckerPoint (hV : finrank K V = k) :
    V.absMulHeight = Projectivization.absMulHeight (V.pluckerPoint hV) := by
  subst hV
  rfl

theorem absLogHeight_eq_absLogHeight_pluckerPoint (hV : finrank K V = k) :
    V.absLogHeight = Projectivization.absLogHeight (V.pluckerPoint hV) := by
  subst hV
  rfl

theorem absLogHeight_eq_log_absMulHeight (V : Submodule K (ι → K)) :
    V.absLogHeight = Real.log V.absMulHeight :=
  Projectivization.absLogHeight_eq_log_absMulHeight _

theorem one_le_absMulHeight (V : Submodule K (ι → K)) : 1 ≤ V.absMulHeight :=
  Projectivization.one_le_absMulHeight _

theorem absMulHeight_pos (V : Submodule K (ι → K)) : 0 < V.absMulHeight :=
  Projectivization.absMulHeight_pos _

theorem absMulHeight_ne_zero (V : Submodule K (ι → K)) : V.absMulHeight ≠ 0 :=
  Projectivization.absMulHeight_ne_zero _

theorem absLogHeight_nonneg (V : Submodule K (ι → K)) : 0 ≤ V.absLogHeight :=
  Projectivization.absLogHeight_nonneg _

@[simp]
theorem absMulHeight_bot : (⊥ : Submodule K (ι → K)).absMulHeight = 1 :=
  have := subsingleton_powersetCard_finrank (.inl (finrank_bot K (ι → K)))
  Projectivization.absMulHeight_eq_one_of_subsingleton _

@[simp]
theorem absLogHeight_bot : (⊥ : Submodule K (ι → K)).absLogHeight = 0 := by
  rw [absLogHeight_eq_log_absMulHeight, absMulHeight_bot, Real.log_one]

@[simp]
theorem absMulHeight_top : (⊤ : Submodule K (ι → K)).absMulHeight = 1 :=
  have := subsingleton_powersetCard_finrank (V := (⊤ : Submodule K (ι → K)))
    (.inr (by rw [finrank_top, finrank_fintype_fun_eq_card]))
  Projectivization.absMulHeight_eq_one_of_subsingleton _

@[simp]
theorem absLogHeight_top : (⊤ : Submodule K (ι → K)).absLogHeight = 0 := by
  rw [absLogHeight_eq_log_absMulHeight, absMulHeight_top, Real.log_one]

theorem absMulHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).absMulHeight = NumberField.absMulHeight x := by
  have hV : finrank K (span K {x} : Submodule K (ι → K)) = 1 := finrank_span_singleton hx
  rw [absMulHeight_eq_absMulHeight_pluckerPoint hV, pluckerPoint_span_singleton hx hV,
    Projectivization.absMulHeight_mk,
    ← NumberField.absMulHeight_comp_equiv Set.powersetCard.ofSingleton (plucker 1 ![x]),
    plucker_one_comp]

theorem absLogHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).absLogHeight = NumberField.absLogHeight x := by
  rw [absLogHeight_eq_log_absMulHeight, absMulHeight_span_singleton hx,
    NumberField.absLogHeight_eq_log_absMulHeight]

theorem absMulHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).absMulHeight = NumberField.absMulHeight (plucker k v) := by
  have hV : finrank K (span K (Set.range v)) = k :=
    (finrank_span_eq_card hv).trans (Fintype.card_fin k)
  rw [absMulHeight_eq_absMulHeight_pluckerPoint hV, pluckerPoint_span_range hv hV,
    Projectivization.absMulHeight_mk]

theorem absLogHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).absLogHeight = NumberField.absLogHeight (plucker k v) := by
  rw [absLogHeight_eq_log_absMulHeight, absMulHeight_span_range hv,
    NumberField.absLogHeight_eq_log_absMulHeight]

theorem absMulHeight_eq [NumberField K] (V : Submodule K (ι → K)) :
    V.absMulHeight = V.mulHeight ^ ((finrank ℚ K : ℝ))⁻¹ :=
  Projectivization.absMulHeight_eq _

theorem absLogHeight_eq [NumberField K] (V : Submodule K (ι → K)) :
    V.absLogHeight = ((finrank ℚ K : ℝ))⁻¹ * V.logHeight := by
  rw [absLogHeight_eq_log_absMulHeight, absMulHeight_eq, Real.log_rpow (mulHeight_pos V),
    logHeight_eq_log_mulHeight, mul_comm]

end Absolute

end Submodule

section Examples

open Submodule

example : (span ℚ {![(1 : ℚ), 3]}).mulHeight = 3 := by
  rw [mulHeight_span_singleton (by simp), Height.mulHeight_swap,
    ← Height.mulHeight₁_eq_mulHeight, Rat.mulHeight₁_eq_max]
  norm_num

example : (⊤ : Submodule ℚ (Fin 2 → ℚ)).mulHeight = 1 ∧
    (⊤ : Submodule ℚ (Fin 2 → ℚ)).mulHeight < (span ℚ {![(1 : ℚ), 3]}).mulHeight := by
  refine ⟨mulHeight_top, ?_⟩
  rw [mulHeight_top]
  rw [show (span ℚ {![(1 : ℚ), 3]}).mulHeight = 3 from by
    rw [mulHeight_span_singleton (by simp), Height.mulHeight_swap,
      ← Height.mulHeight₁_eq_mulHeight, Rat.mulHeight₁_eq_max]
    norm_num]
  norm_num

example {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {x : ι → K} (hx : x ≠ 0) :
    (⊥ : Submodule K (ι → K)).mulHeight = 1 ∧ (⊤ : Submodule K (ι → K)).mulHeight = 1 ∧
      (span K {x}).mulHeight = Height.mulHeight x :=
  ⟨mulHeight_bot, mulHeight_top, mulHeight_span_singleton hx⟩

end Examples

end
