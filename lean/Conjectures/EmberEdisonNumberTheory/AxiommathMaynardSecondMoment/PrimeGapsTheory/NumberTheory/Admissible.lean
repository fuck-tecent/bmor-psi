import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.FinEnum
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IntervalCases

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.NumberTheory.Admissible (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

namespace Finset

def Admissible (H : Finset ℕ) : Prop := ∀ p : ℕ, p.Prime → ∃ a : ℕ, ∀ h ∈ H, ¬ (h ≡ a [MOD p])

lemma admissible_def (H : Finset ℕ) :
    H.Admissible ↔ ∀ p : ℕ, p.Prime → ∃ a : ℕ, ∀ h ∈ H, ¬ (h ≡ a [MOD p]) := .rfl

lemma admissible_iff_forall_prime_exists_lt_forall_not_modEq (H : Finset ℕ) : H.Admissible ↔
    ∀ p : ℕ, p.Prime → ∃ a < p, ∀ h ∈ H, ¬ (h ≡ a [MOD p]) := by
  rw [admissible_def]
  refine ⟨fun hyp p hp ↦ ?_, fun hyp p hp ↦ (hyp p hp).imp fun _ ha ↦ ha.2⟩
  obtain ⟨a, ha⟩ := hyp p hp
  exact ⟨a % p, Nat.mod_lt _ hp.pos, fun h hh hmod ↦ ha h hh (hmod.trans (Nat.mod_modEq a p))⟩

theorem Admissible.exists_lt_forall_not_modEq {H : Finset ℕ} (h : H.Admissible)
    {p : ℕ} (hp : p.Prime) : ∃ a < p, ∀ h ∈ H, ¬ (h ≡ a [MOD p]) :=
  (admissible_iff_forall_prime_exists_lt_forall_not_modEq H).mp h p hp

lemma admissible_iff_forall_prime_exists_lt_mod_ne (H : Finset ℕ) : H.Admissible ↔
    ∀ p : ℕ, p.Prime → ∃ a < p, ∀ h ∈ H, h % p ≠ a := by
  rw [admissible_iff_forall_prime_exists_lt_forall_not_modEq]
  exact forall₂_congr fun p hp ↦ exists_congr fun a ↦ by grind [Nat.ModEq, Nat.mod_eq_of_lt]

lemma admissible_iff_forall_prime_exists_ZMod_nequiv (H : Finset ℕ) : H.Admissible ↔
    ∀ p : ℕ, p.Prime → ∃ a : ZMod p, ∀ h ∈ H, (h : ZMod p) ≠ a := by
  simp_rw [admissible_def, ← ZMod.natCast_eq_natCast_iff]
  refine forall₂_congr fun p hp ↦ ?_
  have := NeZero.mk hp.ne_zero
  rw [(ZMod.natCast_zmod_surjective (n := p)).exists]

theorem Admissible.subset {H₂ : Finset ℕ} (hH₂ : H₂.Admissible) {H₁ : Finset ℕ}
    (hsub : H₁ ⊆ H₂) : H₁.Admissible := fun p hp ↦
  (hH₂ p hp).imp fun _ ha h hh ↦ ha h (hsub hh)

def diameter (H : Finset ℕ) : ℕ := H.sup id - H.min.getD 0

theorem diameter_eq_max_sub_min {H : Finset ℕ} (h : H.Nonempty) :
    H.diameter = H.max' h - H.min' h := by
  rw [diameter, ← sup'_eq_sup h, ← max'_eq_sup' H h, ← coe_min' h]
  norm_cast

section ReductionAndDecidability

theorem exists_lt_forall_mod_ne_of_card_lt {H : Finset ℕ} {p : ℕ}
    (hpk : #H < p) : ∃ a < p, ∀ h ∈ H, h % p ≠ a := by
  have := NeZero.mk (n := p) (by grind)
  have himg : #(H.image ((↑) : ℕ → ZMod p)) < #(univ : Finset (ZMod p)) := by
    rw [card_univ, ZMod.card]
    exact card_image_le.trans_lt hpk
  obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card himg
  refine ⟨a.val, a.val_lt, fun h hh heq ↦ ha (mem_image.mpr ⟨h, hh, ?_⟩)⟩
  rwa [← (ZMod.val_injective p).eq_iff, ZMod.val_natCast]

theorem admissible_iff_le_card (H : Finset ℕ) :
    H.Admissible ↔ ∀ p ≤ #H, p.Prime → ∃ a < p, ∀ x ∈ H, x % p ≠ a := by
  rw [admissible_iff_forall_prime_exists_lt_mod_ne]
  refine ⟨fun hadm _ _ hp ↦ hadm _ hp, fun h p hp ↦ ?_⟩
  by_cases hpcard : #H < p
  · exact exists_lt_forall_mod_ne_of_card_lt hpcard
  · exact h p (not_lt.mp hpcard) hp

instance instDecidablePredAdmissible : DecidablePred Admissible :=
  fun H ↦ decidable_of_iff' _ (admissible_iff_le_card H)

end ReductionAndDecidability

end Finset

open Finset

namespace PrimeGaps

def H5 : Finset ℕ := {0, 2, 6, 8, 12}

@[simp] theorem admissible_H5 : H5.Admissible := by decide

@[simp] theorem diameter_H5 : H5.diameter = 12 := rfl

@[simp] theorem card_H5 : #H5 = 5 := rfl

def H105 : Finset ℕ :=
  {0, 10, 12, 24, 28, 30, 34, 42, 48, 52, 54, 64, 70, 72, 78,
  82, 90, 94, 100, 112, 114, 118, 120, 124, 132, 138, 148, 154, 168, 174, 178, 180, 184, 190, 192,
  202, 204, 208, 220, 222, 232, 234, 250, 252, 258, 262, 264, 268, 280, 288, 294, 300, 310, 322,
  324, 328, 330, 334, 342, 352, 358, 360, 364, 372, 378, 384, 390, 394, 400, 402, 408, 412, 418,
  420, 430, 432, 442, 444, 450, 454, 462, 468, 472, 478, 484, 490, 492, 498, 504, 510, 528, 532,
  534, 538, 544, 558, 562, 570, 574, 580, 582, 588, 594, 598, 600}

theorem admissible_H105 : H105.Admissible := by set_option maxRecDepth 1184 in decide

set_option maxRecDepth 1500 in
theorem diameter_H105 : H105.diameter = 600 := rfl

set_option maxRecDepth 1500 in
theorem card_H105 : #H105 = 105 := rfl

end PrimeGaps
