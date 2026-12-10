import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.PeriodClosing
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.WeightedRow
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Model.DeviationEvent
import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612

/-
Candidate port from goldbach-frontier b9a1090c996159da138958e0939535a836e49d63.
Original authors and contributors; Apache-2.0. Exact inputs and source removals are bound in the adjacent manifest.
Isolated static candidate: no compilation or formal verification has been run.
-/

namespace Goldbach.GlobalDeviation
open Goldbach
open Finset
open scoped Classical
noncomputable section

def tau (p : PSExponents) : ℝ := ξ p / 4

def shellScale (X : ℕ) (p : PSExponents) : ℝ := x X ^ (1 - tau p)

theorem tau_pos (p : PSExponents) : 0 < tau p := by
  exact div_pos (div_pos p.s_pos (by norm_num)) (by norm_num)

theorem shellScale_pos {X : ℕ} (hX : 0 < X) (p : PSExponents) :
    0 < shellScale X p := by
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hX) _

def fineWidth (X N : ℕ) (p : PSExponents := fixedExponents) : ℝ := Λ X p / (N : ℝ)

def Targets (σ : ℝ) (X : ℕ) (A : Finset ℕ) (p : PSExponents := fixedExponents) : Prop :=
  A ⊆ deviationSet σ X ∧ A.card = ⌈x X ^ a p⌉₊

theorem targets_subset_Icc {σ : ℝ} {X : ℕ} {A : Finset ℕ} {p : PSExponents}
    (hA : Targets σ X A p) : A ⊆ Finset.Icc X (2 * X) :=
  hA.1.trans (deviationSet_subset_Icc σ X)

theorem targets_even {σ : ℝ} {X n : ℕ} {A : Finset ℕ} {p : PSExponents}
    (hA : Targets σ X A p) (hn : n ∈ A) : Even n :=
  even_of_mem_deviationSet (hA.1 hn)

/-- Map the targets to signed integers. `Finset.card_map` preserves the cardinality. -/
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

/-! ## Witnesses and the signed periods (§6) -/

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

/-! ## Module 1 · elementary estimates -/

/-- Module 1, §1 `ps_log_budget`. Absorb a fixed logarithmic power and constant. -/
def ps_signed_gap (σ : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents,
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
      ∀ n ∈ deviationSet σ X,
        shellScale X p / 2 ≤ σ * (addCount (f X) (f X) (Y X) n).re

/-! ## Module 3 · the spectrum and its shell -/

/-- Module 3, §2 `ps_arc_bounds`. Pointwise estimates for every eligible lifted rational arc. -/
def ps_grid_norm : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    gridMean (P X) (grid (P X)) (F X) ≤ x X ^ (1 + ξ p / 2)

/-- Module 3, §2 `ps_shell_mass`. Spectrum size, retained mass, and uniform model bound on the shell. -/
def ps_shell_mass (σ : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, Targets σ X A p →
      ((Spec X A p).card : ℝ) / P X ≤ 1 / (η X p ^ 2 * m A) ∧
      shellScale X p / 4 ≤ gridMean (P X) (ℋ X A p) (F X) ∧
      ∀ k ∈ ℋ X A p, ‖Sg X (α_k X k)‖ ≤ x X ^ (1 - a p + p.s + ξ p)

/-! ## Module 4 · Heath–Brown decomposition and Type I estimates -/

/-- Module 4, §3 `ps_hb_boxes`. Exact signed box decomposition and its dyadic count. -/
def ps_box_discard : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (box : Box X) (k : ℕ), box.U ≤ Y X → k < P X → B₀ X p ≤ B_k X k →
      ((box.U : ℝ) ≤ x X ^ u p ∨
        ∃ i : Fin (box.j + box.j), box.j ≤ i.val ∧ x X ^ b p ≤ (box.D i : ℝ)) →
      ‖box.val (α_k X k)‖ ≤ V X p

/-! ## Module 5 · product cutoff, rectangles, and the shell residual -/

/-- Module 5, §3 `ps_group_lengths`. Split the factors into two nonempty groups of suitable lengths. -/
def ps_group_lengths : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (l : ℕ) (length : Fin l → ℕ), 1 ≤ l → l ≤ 8 →
      (∀ i, 1 ≤ length i ∧ (length i : ℝ) ≤ x X ^ b p) →
      x X ^ u p < ∏ i, (length i : ℝ) →
      ∃ I : Finset (Fin l), I.Nonempty ∧ Iᶜ.Nonempty ∧
        x X ^ r p ≤ (∏ i ∈ I, (length i : ℝ)) ∧
        (∏ i ∈ I, (length i : ℝ)) ≤ x X ^ u p ∧ 2 ≤ ∏ i ∈ Iᶜ, length i

/-- Module 5, §3 `ps_cutoff_modes`. Expand the product cutoff exactly and bound the mode weights. -/
def ps_box_rectangles (σ : ℝ) : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (box : Box X), Targets σ X A p →
      x X ^ u p < (box.U : ℝ) → box.U ≤ Y X → (∀ i, (box.D i : ℝ) ≤ x X ^ b p) →
      ∃ (l : ℕ) (T : Fin l → Piece), l ≤ 64 ∧
        (∀ i, Admissible X A (T i) p) ∧ ∀ α : ℝ, box.val α = ∑ i, (T i).val α

/-- Module 5, §3 `ps_box_package`. One family of admissible pieces with a small shell residual. -/
def ps_box_package (σ : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ A : Finset ℕ, Targets σ X A p →
      ∃ (l : ℕ) (T : Fin l → Piece), (l : ℝ) ≤ x X ^ ξ p ∧
        (∀ i, Admissible X A (T i) p) ∧
        gridNorm (P X) (ℋ X A p) (residual X T) ≤ Real.sqrt (shellScale X p) / 16

/-! ## Module 6 · weighted rows and common quotients -/

/-- Module 6, §5 `ps_piece_bad_mass`. Bound a whole piece's mean square on rows below threshold. -/
def ps_piece_bad_mass (σ : ℝ) : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (E : Finset ℕ), Targets σ X A p →
      Admissible X A T p → E ⊆ Spec X A p →
      (∀ k ∈ E, pieceRow X A T k ≤ W_T X A T p) →
      gridMean (P X) E T.val ≤ 8 * x X ^ (1 + 8 * ξ p) * v X p

/-- Module 6, §5 `ps_good_piece`. Extract one piece with many good points in any massive subshell. -/
def ps_good_piece (σ : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A E : Finset ℕ), Targets σ X A p → E ⊆ ℋ X A p → shellScale X p / 8 ≤ gridMean (P X) E (F X) →
      ∃ T : Piece, Admissible X A T p ∧ goodCountLower X p ≤ ((𝒢_T X A T E p).card : ℝ)

/-- Module 6, §5 `ps_fine_rows`. Triple count, normalized diagonal and tail, and fine-triple lower bound. -/
def ps_fine_rows (σ : ℝ) : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (k : ℕ), Targets σ X A p → Admissible X A T p →
      W_T X A T p ≤ pieceRow X A T k →
      let total : ℝ := (tripleSet (Aℤ A) T.N).card
      let fine : ℝ := (fineTriples (Aℤ A) T.N (α_k X k) (fineWidth X T.N p)).card
      total ≤ Dv X p * (m A) ^ 2 ∧
        v X p * (m A) ^ 2 ≤ (T.N : ℝ) * m A + fine + total / (2 * Λ X p) ∧
        v X p * (m A) ^ 2 / 2 ≤ fine

/-- Module 6, §6 `ps_common_quotients`. Count triples with common witnesses and locate their quotients. -/
def ps_common_quotients (σ : ℝ) : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (Θ : Finset ℕ), Targets σ X A p → Admissible X A T p →
      Θ.Nonempty → Θ ⊆ grid (P X) → (∀ k ∈ Θ, W_T X A T p ≤ pieceRow X A T k) →
      v X p * (m A) ^ 2 / 4 ≤ ((commonTriples X A T.N Θ p).card : ℝ) ∧
      ∀ h ∈ commonQuotients X A T.N Θ p, h ≠ 0 ∧ |h| * (T.N : ℤ) ≤ (X : ℤ) ∧
        ω X p * Θ.card ≤ (witnessCount (P X) Θ h (fineWidth X T.N p) : ℝ)

/-! ## Module 7 · progression closing and fixed-exponent assembly -/

/-- Module 7, §6 `ps_pi_grid`. Exact-grid upper bound for signed periods at an arbitrary witness fraction. -/
def ps_pi_grid : Prop :=
  ∀ (modulus X : ℕ) (Θ : Finset ℕ) (fraction : ℝ), 0 < fraction → fraction ≤ 1 →
    Θ ⊆ grid modulus → Θ.Nonempty → 2 * detectorLength fraction * X < modulus →
    ((periodSet modulus X Θ fraction).card : ℝ) ≤
      (detectorLength fraction : ℝ) ^ 3 * modulus / Θ.card

/-- Module 7, §6 `ps_multiples`. Lower bound for the multiple count and divisor control of collisions. -/
def ps_multiples (σ : ℝ) : Prop :=
  ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (Θ : Finset ℕ), Targets σ X A p → Admissible X A T p →
      Θ ⊆ grid (P X) →
      (∀ h ∈ commonQuotients X A T.N Θ p, h ≠ 0 ∧ |h| * (T.N : ℤ) ≤ (X : ℤ) ∧
        ω X p * Θ.card ≤ (witnessCount (P X) Θ h (fineWidth X T.N p) : ℝ)) →
      (T.N : ℝ) * x X ^ (-42 * ξ p) / 1056 ≤ (J X T.N p : ℝ) ∧
      ((commonQuotients X A T.N Θ p).card : ℝ) * J X T.N p ≤
        Dv X p * (periodSet (P X) X Θ (ω X p)).card

/-- Module 7, §6 `ps_progression_fiber`. Bound the triple fiber over each nonzero signed quotient. -/
def ps_progression_fiber (σ : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (N : ℕ) (h : ℤ), A ⊆ deviationSet σ X → 1 ≤ N → h ≠ 0 →
      (((tripleSet (Aℤ A) N).filter (fun t => tripleQuot t = h)).card : ℝ) ≤
        m A * x X ^ ξ p * Real.sqrt N

/-- Module 7, §6 `ps_progression_close`. Quantitative closing estimate from many good grid points. -/
def ps_progression_close (σ : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ (A : Finset ℕ) (T : Piece) (Θ : Finset ℕ), Targets σ X A p → Admissible X A T p →
      Θ ⊆ grid (P X) → goodCountLower X p ≤ (Θ.card : ℝ) →
      (∀ k ∈ Θ, W_T X A T p ≤ pieceRow X A T k) →
      m A * Real.sqrt T.N ≤ (4224 * 16 * 33 ^ 3 : ℝ) * x X ^ (1 / 2 + 130 * ξ p)

/-- Module 7, §7 `ps_no_subset`. The progression exponent margin excludes a target-sized subset. -/
def ps_no_subset (σ : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : PSExponents, p.c + 130 * ξ p < r p / 2 →
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → ∀ A : Finset ℕ, ¬ Targets σ X A p

/-- Module 7, §7 `goldbach_power_saving`. The fixed power saving on every dyadic interval. -/
def ps_target (σ : ℝ) : Prop :=
  DirichletLZerosOnLine → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    ((deviationSet σ X).card : ℝ) ≤ C * (X : ℝ) ^ (1 / 2 - c₀)

/-! ## Module 8 · Appendix A, exponent ranges -/


end
end Goldbach.GlobalDeviation
