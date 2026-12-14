import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.ExceptionalAuxArith
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.HeathBrown
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.PeriodClosing
import Statements

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.PowerSavingDefs (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

abbrev P₀ := Q₀
def fineWidth (X N : ℕ) (p : PSExponents := fixedExponents) : ℝ := Λ X p / (N : ℝ)

def Targets (X : ℕ) (A : Finset ℕ) (p : PSExponents := fixedExponents) : Prop :=
  A ⊆ sumFailures X ∧ A.card = ⌈x X ^ a p⌉₊

def gridNorm (modulus : ℕ) (E : Finset ℕ) (Z : ℝ → ℂ) : ℝ :=
  Real.sqrt (gridMean modulus E Z)

def chosenArc (X k : ℕ) : {d : ArcData // 3 ≤ X → Arc (Q X) (α_k X k) d} :=
  Classical.choice <| by
    by_cases hX : 3 ≤ X
    · have hQ : 0 < Q X := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr
        (show 1 ≤ (X : ℝ) by exact_mod_cast (show 1 ≤ X by omega)))
      obtain ⟨q, n, β, i, hq, hqQ, hn, hβ, hα⟩ := Exc.exists_approx (α_k X k) hQ
      exact ⟨⟨⟨q, n, β, i⟩, fun _ => ⟨hq, hqQ, hn, hβ, hα⟩⟩⟩
    · exact ⟨⟨⟨1, 0, 0, 0⟩, fun h => (hX h).elim⟩⟩

def B_k (X k : ℕ) : ℝ := B X (chosenArc X k).val

def Spec (X : ℕ) (A : Finset ℕ) (p : PSExponents := fixedExponents) : Finset ℕ :=
  (grid (P X)).filter fun k => η X p * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖

def ℋ (X : ℕ) (A : Finset ℕ) (p : PSExponents := fixedExponents) : Finset ℕ :=
  (Spec X A p).filter fun k => B₀ X p ≤ B_k X k

def Admissible (X : ℕ) (A : Finset ℕ) (T : Piece) (p : PSExponents := fixedExponents) : Prop :=
  2 ≤ T.M ∧ 1 ≤ T.N ∧ T.M * T.N ≤ Y X ∧
    x X ^ r p ≤ (T.N : ℝ) ∧ (T.N : ℝ) ≤ m A * x X ^ (-p.s) ∧
    (∀ h i : ℕ, ‖T.a h i‖ ≤ Bcoef X p ∧ ‖T.b h i‖ ≤ Bcoef X p) ∧
    (∑ h ∈ range (U_N T.N), modeWeight T.N h) ≤ Bcoef X p

def pieceRow (X : ℕ) (A : Finset ℕ) (T : Piece) (k : ℕ) : ℝ :=
  weightedRow (Aℤ A) T.M T.N (α_k X k)

def W_T (X : ℕ) (A : Finset ℕ) (T : Piece) (p : PSExponents := fixedExponents) : ℝ :=
  v X p * (T.N : ℝ) * (m A) ^ 2

def 𝒢_T (X : ℕ) (A : Finset ℕ) (T : Piece) (E : Finset ℕ)
    (p : PSExponents := fixedExponents) : Finset ℕ :=
  E.filter fun k => W_T X A T p ≤ pieceRow X A T k

def witnessCount (modulus : ℕ) (Θ : Finset ℕ) (h : ℤ) (width : ℝ) : ℕ :=
  (Θ.filter fun k => torusDist ((h : ℝ) * gridPoint modulus k) ≤ width).card

def commonTriples (X : ℕ) (A : Finset ℕ) (N : ℕ) (Θ : Finset ℕ)
    (p : PSExponents := fixedExponents) : Finset ((ℤ × ℤ) × ℕ) :=
  (tripleSet (Aℤ A) N).filter fun t =>
    ω X p * Θ.card ≤ (witnessCount (P X) Θ (tripleQuot t) (fineWidth X N p) : ℝ)

def commonQuotients (X : ℕ) (A : Finset ℕ) (N : ℕ) (Θ : Finset ℕ)
    (p : PSExponents := fixedExponents) : Finset ℤ :=
  (commonTriples X A N Θ p).image tripleQuot

def periodSet (modulus X : ℕ) (Θ : Finset ℕ) (fraction : ℝ) : Finset ℤ :=
  (Icc (-(X : ℤ)) X).filter fun h =>
    fraction * Θ.card ≤ (witnessCount modulus Θ h (detectorWidth (detectorLength fraction)) : ℝ)

def goodCountLower (X : ℕ) (p : PSExponents := fixedExponents) : ℝ :=
  (P X : ℝ) * x X ^ (-1 / 2 - 3 * ξ p) / 16

def ps_signed_gap : Prop :=
  DirichletLZerosOnLine → ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ n ∈ sumFailures X, (addCount (f X) (f X) (Y X) n).re ≤ -x X / 2

def ps_grid_norm : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    gridMean (P X) (grid (P X)) (F X) ≤ x X ^ (1 + ξ p / 2)

def ps_shell_mass : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, Targets X A p →
      ((Spec X A p).card : ℝ) / P X ≤ 1 / (η X p ^ 2 * m A) ∧
      x X / 4 ≤ gridMean (P X) (ℋ X A p) (F X) ∧
      ∀ k ∈ ℋ X A p, ‖Sg X (α_k X k)‖ ≤ x X ^ (1 - a p + p.s + ξ p)

def ps_box_discard : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (box : Box X) (k : ℕ), box.U ≤ Y X → k < P X → B₀ X p ≤ B_k X k →
      ((box.U : ℝ) ≤ x X ^ u p ∨
        ∃ i : Fin (box.j + box.j), box.j ≤ i.val ∧ x X ^ b p ≤ (box.D i : ℝ)) →
      ‖box.val (α_k X k)‖ ≤ V X p

def ps_group_lengths : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (l : ℕ) (length : Fin l → ℕ), 1 ≤ l → l ≤ 8 →
      (∀ i, 1 ≤ length i ∧ (length i : ℝ) ≤ x X ^ b p) →
      x X ^ u p < ∏ i, (length i : ℝ) →
      ∃ I : Finset (Fin l), I.Nonempty ∧ Iᶜ.Nonempty ∧
        x X ^ r p ≤ (∏ i ∈ I, (length i : ℝ)) ∧
        (∏ i ∈ I, (length i : ℝ)) ≤ x X ^ u p ∧ 2 ≤ ∏ i ∈ Iᶜ, length i

def ps_box_rectangles : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (box : Box X), Targets X A p →
      x X ^ u p < (box.U : ℝ) → box.U ≤ Y X → (∀ i, (box.D i : ℝ) ≤ x X ^ b p) →
      ∃ (l : ℕ) (T : Fin l → Piece), l ≤ 64 ∧
        (∀ i, Admissible X A (T i) p) ∧ ∀ α : ℝ, box.val α = ∑ i, (T i).val α

def ps_box_package : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, Targets X A p →
      ∃ (l : ℕ) (T : Fin l → Piece), (l : ℝ) ≤ x X ^ ξ p ∧
        (∀ i, Admissible X A (T i) p) ∧
        gridNorm (P X) (ℋ X A p) (residual X T) ≤ Real.sqrt (x X) / 16

def ps_piece_bad_mass : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (E : Finset ℕ), Targets X A p →
      Admissible X A T p → E ⊆ Spec X A p →
      (∀ k ∈ E, pieceRow X A T k ≤ W_T X A T p) →
      gridMean (P X) E T.val ≤ 8 * x X ^ (1 + 8 * ξ p) * v X p

def ps_good_piece : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A E : Finset ℕ), Targets X A p → E ⊆ ℋ X A p → x X / 8 ≤ gridMean (P X) E (F X) →
      ∃ T : Piece, Admissible X A T p ∧ goodCountLower X p ≤ ((𝒢_T X A T E p).card : ℝ)

def ps_fine_rows : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (k : ℕ), Targets X A p → Admissible X A T p →
      W_T X A T p ≤ pieceRow X A T k →
      let total : ℝ := (tripleSet (Aℤ A) T.N).card
      let fine : ℝ := (fineTriples (Aℤ A) T.N (α_k X k) (fineWidth X T.N p)).card
      total ≤ Dv X p * (m A) ^ 2 ∧
        v X p * (m A) ^ 2 ≤ (T.N : ℝ) * m A + fine + total / (2 * Λ X p) ∧
        v X p * (m A) ^ 2 / 2 ≤ fine

def ps_common_quotients : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (Θ : Finset ℕ), Targets X A p → Admissible X A T p →
      Θ.Nonempty → Θ ⊆ grid (P X) → (∀ k ∈ Θ, W_T X A T p ≤ pieceRow X A T k) →
      v X p * (m A) ^ 2 / 4 ≤ ((commonTriples X A T.N Θ p).card : ℝ) ∧
      ∀ h ∈ commonQuotients X A T.N Θ p, h ≠ 0 ∧ |h| * (T.N : ℤ) ≤ (X : ℤ) ∧
        ω X p * Θ.card ≤ (witnessCount (P X) Θ h (fineWidth X T.N p) : ℝ)

def ps_pi_grid : Prop :=
  ∀ (modulus X : ℕ) (Θ : Finset ℕ) (fraction : ℝ), 0 < fraction → fraction ≤ 1 →
    Θ ⊆ grid modulus → Θ.Nonempty → 2 * detectorLength fraction * X < modulus →
    ((periodSet modulus X Θ fraction).card : ℝ) ≤
      (detectorLength fraction : ℝ) ^ 3 * modulus / Θ.card

def ps_multiples : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (Θ : Finset ℕ), Targets X A p → Admissible X A T p →
      Θ ⊆ grid (P X) →
      (∀ h ∈ commonQuotients X A T.N Θ p, h ≠ 0 ∧ |h| * (T.N : ℤ) ≤ (X : ℤ) ∧
        ω X p * Θ.card ≤ (witnessCount (P X) Θ h (fineWidth X T.N p) : ℝ)) →
      (T.N : ℝ) * x X ^ (-42 * ξ p) / 1056 ≤ (J X T.N p : ℝ) ∧
      ((commonQuotients X A T.N Θ p).card : ℝ) * J X T.N p ≤
        Dv X p * (periodSet (P X) X Θ (ω X p)).card

def ps_progression_fiber : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (N : ℕ) (h : ℤ), A ⊆ sumFailures X → 1 ≤ N → h ≠ 0 →
      (((tripleSet (Aℤ A) N).filter (fun t => tripleQuot t = h)).card : ℝ) ≤
        m A * x X ^ ξ p * Real.sqrt N

def ps_progression_close : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (Θ : Finset ℕ), Targets X A p → Admissible X A T p →
      Θ ⊆ grid (P X) → goodCountLower X p ≤ (Θ.card : ℝ) →
      (∀ k ∈ Θ, W_T X A T p ≤ pieceRow X A T k) →
      m A * Real.sqrt T.N ≤ (4224 * 16 * 33 ^ 3 : ℝ) * x X ^ (1 / 2 + 130 * ξ p)

def ps_no_subset : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, p.c + 130 * ξ p < r p / 2 →
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → ∀ A : Finset ℕ, ¬ Targets X A p

def ps_target : Prop :=
  DirichletLZerosOnLine → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (1 / 2 - c₀)

def Saving (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (1 / 2 - c)

def progressionSlack (c : ℝ) : ℝ := min (rangeGap c) (progressionGap c) / 20
def rankSlack (c : ℝ) : ℝ := rangeGap c / 20
def highShell (X : ℕ) (A : Finset ℕ) (p : PSExponents := fixedExponents) : Finset ℕ :=
  (ℋ X A p).filter fun k => 2 * V X p ≤ ‖F X (α_k X k)‖

def ps_progression_range : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / 10 → DirichletLZerosOnLine → Saving c

def ps_unit_on_shell : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ k d : ℕ, k < P X → B₀ X p ≤ B_k X k → 1 ≤ d → d ≤ X →
      ‖expSum (unitDensity d) (Y X) (α_k X k)‖ ≤ x X ^ (1 - a p + p.s + 2 * ξ p)

def ps_high_shell : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, Targets X A p →
      x X / 8 ≤ gridMean (P X) (highShell X A p) (F X) ∧
      ∀ k ∈ highShell X A p, ∀ d : ℕ, 1 ≤ d → d ≤ X → V X p ≤ ‖stepError X d (α_k X k)‖

def ps_rank_occupancy : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ C : ℝ, 0 < C ∧
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → ∀ (A : Finset ℕ) (d : ℕ) (t : ℝ),
      Targets X A p → 1 ≤ d → d ≤ X → 0 ≤ t → t ≤ 1 / 2 →
      (witnessCount (P X) (highShell X A p) (d : ℤ) t : ℝ) ≤
        C * (P X : ℝ) * x X * L X ^ 4 * max t ((d : ℝ) / x X) / V X p ^ 2

def ps_rank_range : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / 6 → DirichletLZerosOnLine → Saving c

end
end Goldbach
