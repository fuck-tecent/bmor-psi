import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions.Goldbach.EnergyKRow
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions.Goldbach.GeneralCoefficient

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.EnergyKDefs (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

def energy (k : ℕ) (A : Finset ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin k => A) ×ˢ Fintype.piFinset (fun _ : Fin k => A)).filter
    (fun q => ∑ i, q.1 i = ∑ i, q.2 i)).card

namespace EnergyK

noncomputable section

def tuples (A : Finset ℕ) (k : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => A

def tupleSum {k : ℕ} (t : Fin k → ℕ) : ℤ := ∑ i, (t i : ℤ)

def specExp (p : PSExponents) (k : ℕ) : PSExponents where
  c := p.c
  s := p.s / (k + 1)
  c_pos := p.c_pos
  c_lt := p.c_lt
  s_pos := div_pos p.s_pos (by positivity)
  margin := by
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) k
      linarith
    have h1 : p.s / ((k : ℝ) + 1) ≤ p.s := div_le_self p.s_pos.le hk
    have h2 := p.margin
    linarith

def SpecK (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) : Finset ℕ :=
  Spec X A (specExp p k)

def ℋK (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) : Finset ℕ :=
  (SpecK X A p k).filter fun j => B₀ X p ≤ B_k X j

def highShellK (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) : Finset ℕ :=
  (ℋK X A p k).filter fun j => 2 * V X p ≤ ‖F X (α_k X j)‖

def EnergyTargets (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) : Prop :=
  A ⊆ sumFailures X ∧ A.Nonempty ∧ x X ^ a p * (energy k A : ℝ) ≤ m A ^ (2 * k)

def refA (X : ℕ) (p : PSExponents) : Finset ℕ := range ⌈x X ^ a p⌉₊

def ShellBoundsK (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) : Prop :=
  ((SpecK X A p k).card : ℝ) / P X ≤ x X ^ (2 * ξ p - a p) ∧
  ∀ j ∈ ℋK X A p k, ‖Sg X (α_k X j)‖ ≤ x X ^ (1 - a p + p.s + ξ p)

def pieceRowK (X : ℕ) (A : Finset ℕ) (k : ℕ) (T : Piece) (j : ℕ) : ℝ :=
  weightedRowMap (tuples A k) tupleSum T.M T.N (α_k X j)

def W_TK (X : ℕ) (A : Finset ℕ) (k : ℕ) (T : Piece) (p : PSExponents) : ℝ :=
  v X p * (T.N : ℝ) * m A ^ (2 * k)

def 𝒢_TK (X : ℕ) (A : Finset ℕ) (k : ℕ) (T : Piece) (E : Finset ℕ) (p : PSExponents) :
    Finset ℕ :=
  E.filter fun j => W_TK X A k T p ≤ pieceRowK X A k T j

def commonTriplesK (X : ℕ) (A : Finset ℕ) (k N : ℕ) (Θ : Finset ℕ) (p : PSExponents) :
    Finset (((Fin k → ℕ) × (Fin k → ℕ)) × ℕ) :=
  (tripleSetMap (tuples A k) tupleSum N).filter fun t =>
    ω X p * Θ.card ≤ (witnessCount (P X) Θ (quotMap tupleSum t) (fineWidth X N p) : ℝ)

theorem xi_specExp (p : PSExponents) (k : ℕ) : ξ (specExp p k) = ξ p / (k + 1) := by
  change p.s / ((k : ℝ) + 1) / 10000 = p.s / 10000 / ((k : ℝ) + 1)
  ring

theorem eta_pow_lower {X : ℕ} (hx : 1 ≤ x X) (p : PSExponents) (k : ℕ) :
    x X ^ (-(2 * ξ p)) ≤ η X (specExp p k) ^ (2 * k) := by
  have hx0 : 0 < x X := lt_of_lt_of_le one_pos hx
  unfold η
  rw [← Real.rpow_mul_natCast hx0.le, xi_specExp]
  apply Real.rpow_le_rpow_of_exponent_le hx
  have hξ := PowerSavingShell.xi_pos p
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  push_cast
  rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ hk]
  nlinarith

theorem refA_card_lower (X : ℕ) (p : PSExponents) : x X ^ a p ≤ m (refA X p) := by
  unfold m refA
  rw [card_range]
  exact Nat.le_ceil _

theorem refA_card_upper {X : ℕ} (hX : 1 ≤ X) (p : PSExponents) (ha : 0 ≤ a p) :
    m (refA X p) ≤ 2 * x X ^ a p := by
  have hx : 1 ≤ x X := PowerSavingShell.one_le_x hX
  have hone : 1 ≤ x X ^ a p := Real.one_le_rpow hx ha
  unfold m refA
  rw [card_range]
  have h := Nat.ceil_lt_add_one (Real.rpow_nonneg (zero_le_one.trans hx) (a p))
  linarith

end
end EnergyK
end Goldbach
