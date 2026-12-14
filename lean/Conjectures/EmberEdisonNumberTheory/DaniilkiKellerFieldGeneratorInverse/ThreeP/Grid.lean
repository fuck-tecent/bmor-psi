import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/ThreeP/Grid.lean
-/

namespace RationalFibre.ThreeP

 
def GridAffine (f : ℚ → ℚ) (D : ℚ) (r : ℕ) : Prop :=
  ∀ i < r, ∀ α : ℚ, (i : ℚ) / D ≤ α → α ≤ ((i : ℚ) + 1) / D →
    f α = f ((i : ℚ) / D) + (f (((i : ℚ) + 1) / D) - f ((i : ℚ) / D)) * ((α - (i : ℚ) / D) * D)

lemma GridAffine.sub {f g : ℚ → ℚ} {D : ℚ} {r : ℕ} (hf : GridAffine f D r)
    (hg : GridAffine g D r) : GridAffine (fun α => f α - g α) D r := by
  intro i hi α h1 h2
  simp only
  rw [hf i hi α h1 h2, hg i hi α h1 h2]; ring

lemma GridAffine.neg {f : ℚ → ℚ} {D : ℚ} {r : ℕ} (hf : GridAffine f D r) :
    GridAffine (fun α => -f α) D r := by
  intro i hi α h1 h2
  simp only
  rw [hf i hi α h1 h2]; ring

lemma GridAffine.congr {f g : ℚ → ℚ} {D : ℚ} {r : ℕ} (hD : 0 < D) (hf : GridAffine f D r)
    (hfg : ∀ α, 0 ≤ α → α ≤ (r : ℚ) / D → f α = g α) : GridAffine g D r := by
  intro i hi α h1 h2
  have hi0 : (0 : ℚ) ≤ (i : ℚ) / D := by positivity
  have hir : ((i : ℚ) + 1) / D ≤ (r : ℚ) / D := by
    apply div_le_div_of_nonneg_right _ hD.le
    have : (i : ℚ) + 1 ≤ r := by exact_mod_cast hi
    exact this
  have hi1 : (i : ℚ) / D ≤ (r : ℚ) / D := by
    apply div_le_div_of_nonneg_right _ hD.le
    have : (i : ℚ) ≤ r := by exact_mod_cast hi.le
    exact this
  rw [← hfg α (hi0.trans h1) (h2.trans hir), ← hfg _ hi0 hi1,
    ← hfg (((i : ℚ) + 1) / D) (hi0.trans (by
      apply div_le_div_of_nonneg_right _ hD.le; linarith)) hir]
  exact hf i hi α h1 h2


 
theorem lastZero {f : ℚ → ℚ} {D : ℚ} {r : ℕ} (hD : 0 < D) (hf : GridAffine f D r)
    (h0 : f 0 ≤ 0) (hE : 0 < f ((r : ℚ) / D)) :
    ∃ α₁ : ℚ, 0 ≤ α₁ ∧ α₁ < (r : ℚ) / D ∧ f α₁ = 0 ∧
      ∃ ε : ℚ, 0 < ε ∧ ∀ α, α₁ < α → α ≤ α₁ + ε → 0 < f α := by
  classical
  set i := Nat.findGreatest (fun i : ℕ => f ((i : ℚ) / D) ≤ 0) r with hidef
  have hspec : f ((i : ℚ) / D) ≤ 0 :=
    Nat.findGreatest_spec (P := fun i : ℕ => f ((i : ℚ) / D) ≤ 0) (Nat.zero_le r)
      (by simpa using h0)
  have hir : i ≤ r := Nat.findGreatest_le r
  have hilt : i < r := by
    rcases lt_or_eq_of_le hir with h | h
    · exact h
    · exfalso; rw [h] at hspec; linarith
  have hnext : 0 < f (((i : ℚ) + 1) / D) := by
    have h := Nat.findGreatest_is_greatest (P := fun i : ℕ => f ((i : ℚ) / D) ≤ 0)
      (Nat.lt_succ_self i) (Nat.succ_le_of_lt hilt)
    simp only [not_le, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at h
    exact h
  set a := f ((i : ℚ) / D) with ha
  set b := f (((i : ℚ) + 1) / D) with hb
  have hba : 0 < b - a := by linarith
  set β := (i : ℚ) / D with hβ
  have hβ' : ((i : ℚ) + 1) / D = β + 1 / D := by rw [hβ]; ring
  set α₁ := β + (-a) / ((b - a) * D) with hα₁
  have hβ0 : 0 ≤ β := by positivity
  have hfrac0 : 0 ≤ (-a) / ((b - a) * D) := div_nonneg (by linarith) (by positivity)
  have hfrac1 : (-a) / ((b - a) * D) < 1 / D := by
    rw [div_lt_div_iff₀ (by positivity) hD]
    nlinarith
  have hrD : ((i : ℚ) + 1) / D ≤ (r : ℚ) / D := by
    apply div_le_div_of_nonneg_right _ hD.le
    have : (i : ℚ) + 1 ≤ r := by exact_mod_cast hilt
    exact this
  have key : ∀ α, β ≤ α → α ≤ β + 1 / D → f α = a + (b - a) * ((α - β) * D) := by
    intro α h1 h2
    have := hf i hilt α h1 (by rw [hβ']; exact h2)
    rw [this]
  have hα₁D : (α₁ - β) * D = (-a) / (b - a) := by
    rw [hα₁]; field_simp; ring
  refine ⟨α₁, by linarith, by linarith [hβ' ▸ hrD], ?_, β + 1 / D - α₁, by linarith, ?_⟩
  · rw [key α₁ (by linarith) (by linarith), hα₁D]
    field_simp
    ring
  · intro α h1 h2
    rw [key α (by linarith) (by linarith)]
    have : (-a) / (b - a) < (α - β) * D := by
      rw [← hα₁D]
      exact mul_lt_mul_of_pos_right (by linarith) hD
    have h3 : (-a) < (b - a) * ((α - β) * D) := by
      rw [div_lt_iff₀ hba] at this; linarith
    linarith

end RationalFibre.ThreeP
