import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6Defs

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6Compare (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset DS6
open scoped Classical

noncomputable section

private def ResidualBound {α β : Type} (s : ResidualState α β) (p : α) (q : β) : Prop :=
  (∀ x, 0 ≤ s.left x) ∧ (∀ y, 0 ≤ s.right y) ∧
    ∀ x y, offPrime p q x y → tensorValue s.terms x y ≤ s.left x * s.right y

private theorem residual_start {α β : Type} (p : α) (q : β) (D : α → ℝ) :
    ResidualBound (ResidualState.start p q D) p q := by
  refine ⟨fun _ => le_max_left _ _, ?_, ?_⟩
  · intro y
    by_cases hy : y = q <;> simp [ResidualState.start, indicator, hy]
  · intro x y h
    by_cases hy : y = q
    · have hx : x ≠ p := fun hx => h ⟨hx, hy⟩
      simp [ResidualState.start, tensorValue, indicator, hx, hy]
    · simp [ResidualState.start, tensorValue, indicator, hy]

private theorem residual_subtractRight {α β : Type} {s : ResidualState α β} {p : α} {q : β}
    (h : ResidualBound s p q) (D : β → ℝ) : ResidualBound (s.subtractRight D) p q := by
  refine ⟨h.1, fun _ => le_max_left _ _, ?_⟩
  intro x y hOff
  calc
    tensorValue (s.subtractRight D).terms x y = tensorValue s.terms x y - s.left x * D y := by
      simp [ResidualState.subtractRight, tensorValue, sub_eq_add_neg, add_comm]
    _ ≤ s.left x * s.right y - s.left x * D y := sub_le_sub_right (h.2.2 x y hOff) _
    _ = s.left x * (s.right y - D y) := (mul_sub _ _ _).symm
    _ ≤ (s.subtractRight D).left x * (s.subtractRight D).right y :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (h.1 x)

private theorem residual_subtractLeft {α β : Type} {s : ResidualState α β} {p : α} {q : β}
    (h : ResidualBound s p q) (D : α → ℝ) : ResidualBound (s.subtractLeft D) p q := by
  refine ⟨fun _ => le_max_left _ _, h.2.1, ?_⟩
  intro x y hOff
  calc
    tensorValue (s.subtractLeft D).terms x y = tensorValue s.terms x y - D x * s.right y := by
      simp [ResidualState.subtractLeft, tensorValue, sub_eq_add_neg, add_comm]
    _ ≤ s.left x * s.right y - D x * s.right y := sub_le_sub_right (h.2.2 x y hOff) _
    _ = (s.left x - D x) * s.right y := (sub_mul _ _ _).symm
    _ ≤ (s.subtractLeft D).left x * (s.subtractLeft D).right y :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (h.2.1 y)

private theorem residual_chain {α β L R : Type} (chain : Chain L R) (p : α) (q : β)
    (leftScore : L → α → ℝ) (rightScore : R → β → ℝ) :
    ResidualBound (chain.eval p q leftScore rightScore) p q := by
  have hFold (s : ResidualState α β) (h : ResidualBound s p q) (pairs : List (R × L)) :
      ResidualBound (pairs.foldl (fun s pair =>
        (s.subtractRight (rightScore pair.1)).subtractLeft (leftScore pair.2)) s) p q := by
    induction pairs generalizing s with
    | nil => exact h
    | cons pair pairs ih =>
      exact ih _ (residual_subtractLeft (residual_subtractRight h (rightScore pair.1)) (leftScore pair.2))
  have h := hFold _ (residual_start p q (leftScore chain.first)) chain.pairs
  cases hLast : chain.lastRight with
  | none => simpa only [Chain.eval, hLast] using h
  | some D => simpa only [Chain.eval, hLast] using residual_subtractRight h (rightScore D)

theorem ds6_alternating_residual_bound {α β L R : Type} (chain : Chain L R) (p : α) (q : β)
    (leftScore : L → α → ℝ) (rightScore : R → β → ℝ) {x : α} {y : β}
    (hOff : offPrime p q x y) :
    let s := chain.eval p q leftScore rightScore
    tensorValue s.terms x y ≤ s.left x * s.right y :=
  (residual_chain chain p q leftScore rightScore).2.2 x y hOff

theorem ds6_alternating_comparison {α β L R : Type} (chain : Chain L R) (p : α) (q : β)
    (leftScore : L → α → ℝ) (rightScore : R → β → ℝ) (slot : Slot) (peak : ℝ)
    {leftTypes : α → Prop} {rightTypes : β → Prop}
    (hTerminal : (chain.eval p q leftScore rightScore).terminalBound slot peak leftTypes rightTypes)
    {x : α} {y : β} (hx : leftTypes x) (hy : rightTypes y) (hOff : offPrime p q x y) :
    tensorValue ((chain.eval p q leftScore rightScore).corrected slot peak) x y ≤ 0 := by
  let s := chain.eval p q leftScore rightScore
  have h := residual_chain chain p q leftScore rightScore
  change ResidualBound s p q at h
  change s.terminalBound slot peak leftTypes rightTypes at hTerminal
  change tensorValue (s.corrected slot peak) x y ≤ 0
  have hPair := h.2.2 x y hOff
  cases slot with
  | left =>
    have hPeak := mul_le_mul_of_nonneg_right (hTerminal x hx) (h.2.1 y)
    have hCorrect : tensorValue (s.corrected .left peak) x y =
        tensorValue s.terms x y - peak * s.right y := by
      simp [ResidualState.corrected, tensorValue, sub_eq_add_neg, add_comm]
    exact hCorrect.le.trans (sub_nonpos.mpr (hPair.trans hPeak))
  | right =>
    have hPeak := mul_le_mul_of_nonneg_left (hTerminal y hy) (h.1 x)
    have hCorrect : tensorValue (s.corrected .right peak) x y =
        tensorValue s.terms x y - s.left x * peak := by
      simp [ResidualState.corrected, tensorValue, sub_eq_add_neg, add_comm, mul_comm]
    exact hCorrect.le.trans (sub_nonpos.mpr (hPair.trans hPeak))

theorem ds6_terminal_mean {α β : Type} (s : ResidualState α β) (slot : Slot) (peak : ℝ)
    (μ : (α → ℝ) → ℝ) (ν : (β → ℝ) → ℝ) :
    tensorMean μ ν (s.corrected slot peak) = tensorMean μ ν s.terms -
      peak * (match slot with
      | .left => μ (fun _ => 1) * ν s.right
      | .right => μ s.left * ν (fun _ => 1)) := by
  cases slot <;> simp [ResidualState.corrected, tensorMean, sub_eq_add_neg, add_comm]

theorem ds6_certificate_comparison {w : Witness} (hc : Certificate w) {x y : RoughType}
    (hx : w.leftGrid.openType x) (hy : w.rightGrid.openType y)
    (hOff : offPrime RoughType.prime RoughType.prime x y) : tensorValue w.terms x y ≤ 0 :=
  ds6_alternating_comparison w.tables RoughType.prime RoughType.prime (Table.score w.leftGrid)
    (Table.score w.rightGrid) w.terminalSlot w.peak
    (leftTypes := w.leftGrid.openType) (rightTypes := w.rightGrid.openType) hc.terminal hx hy hOff

theorem ds6_symmetric_comparison {α : Type} (p : α) (K : α → α → ℝ) (b : α → ℝ)
    (hRow : ∀ x y, offPrime p p x y → symmetricValue K x y ≤ b x)
    {x y : α} (hOff : offPrime p p x y) : rowCorrected K b x y ≤ 0 := by
  have h₁ := hRow x y hOff
  have h₂ := hRow y x (fun h => hOff ⟨h.2, h.1⟩)
  have hs : symmetricValue K y x = symmetricValue K x y := by simp [symmetricValue, add_comm]
  rw [hs] at h₂
  unfold rowCorrected
  linarith only [h₁, h₂]

theorem ds6_finite_symmetric_comparison {α : Type} [Fintype α] (p : α) (K : α → α → ℝ)
    {x y : α} (hOff : offPrime p p x y) : rowCorrected K (rowMaximum p K) x y ≤ 0 := by
  apply ds6_symmetric_comparison p K (rowMaximum p K) ?_ hOff
  intro u v huv
  have hv : v ∈ univ.filter (offPrime p p u) := mem_filter.mpr ⟨mem_univ v, huv⟩
  have hValue : symmetricValue K u v ∈ insert (0 : ℝ)
      ((univ.filter (offPrime p p u)).image (symmetricValue K u)) :=
    mem_insert_of_mem (mem_image_of_mem (symmetricValue K u) hv)
  unfold rowMaximum
  exact le_sup' (f := id) hValue

theorem ds6_boundary_comparison (leftBoundary rightBoundary : Bool) {v C w₁ w₂ : ℝ}
    (hC : 0 ≤ C) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hBound : |v| ≤ C)
    (hInterior : leftBoundary = false → rightBoundary = false → v ≤ 0) :
    w₁ * w₂ * (v - C * ((if leftBoundary then 1 else 0) +
      (if rightBoundary then 1 else 0))) ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw₁ hw₂)
  have hUpper := (le_abs_self v).trans hBound
  cases leftBoundary <;> cases rightBoundary
  all_goals simp_all
  all_goals linarith

end
end Goldbach
