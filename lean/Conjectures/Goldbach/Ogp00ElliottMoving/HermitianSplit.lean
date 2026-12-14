import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Ring

-- Adapted from OurGoldbachProofs/anon-manuscript, project 00, aeb26a667, Apache 2.0.
-- AllScalesEPSElliott.DirectedSpectral.HermitianSplit with relocated dependencies and adjusted expressions for the proof bundle.

namespace AllScalesEPSElliott.DirectedSpectral

variable {ι : Type*}

def plusPart (U : Matrix ι ι ℂ) : Matrix ι ι ℂ := U + U.conjTranspose

def minusPart (U : Matrix ι ι ℂ) : Matrix ι ι ℂ := Complex.I • (U - U.conjTranspose)

theorem plusPart_isHermitian (U : Matrix ι ι ℂ) : (plusPart U).IsHermitian := by
  simp [Matrix.IsHermitian, plusPart, add_comm]

theorem minusPart_isHermitian (U : Matrix ι ι ℂ) : (minusPart U).IsHermitian := by
  simp [Matrix.IsHermitian, minusPart, Complex.star_def, ← smul_neg, neg_sub]

theorem reconstruct_directed (U : Matrix ι ι ℂ) :
    U = (1 / 2 : ℂ) • (plusPart U - Complex.I • minusPart U) := by
  ext i j
  change U i j = (1 / 2 : ℂ) *
    ((U i j + star (U j i)) - Complex.I * (Complex.I * (U i j - star (U j i))))
  rw [← mul_assoc Complex.I, Complex.I_mul_I, neg_one_mul, sub_neg_eq_add]
  ring

theorem directed_entry_norms [LinearOrder ι] (U : Matrix ι ι ℂ)
    (hsupp : ∀ i j, j ≤ i → U i j = 0) (i j : ι) :
    ‖plusPart U i j‖ = ‖U i j‖ + ‖U.conjTranspose i j‖ ∧
    ‖minusPart U i j‖ = ‖U i j‖ + ‖U.conjTranspose i j‖ := by
  rcases le_total i j with h | h
  · simp [plusPart, minusPart, hsupp j i h]
  · simp [plusPart, minusPart, hsupp i j h]

theorem split_entry_norm_eq [LinearOrder ι] (U : Matrix ι ι ℂ)
    (hsupp : ∀ i j, j ≤ i → U i j = 0) (i j : ι) :
    ‖plusPart U i j‖ = ‖minusPart U i j‖ :=
  (directed_entry_norms U hsupp i j).1.trans (directed_entry_norms U hsupp i j).2.symm

theorem norm_word_phase_le_one {Pos : Type*} (positions : Finset Pos)
    (phase : Pos → ℂ) (hphase : ∀ i ∈ positions, ‖phase i‖ ≤ 1) :
    ‖∏ i ∈ positions, phase i‖ ≤ 1 := by
  rw [Complex.norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg (phase i)) hphase

theorem trace_word_majorant {Word Sample : Type*}
    (words : Finset Word) (samples : Finset Sample)
    (phase : Word → ℂ) (mass : Sample → ℝ) (residue : Word → Sample → ℝ)
    (hphase : ∀ w ∈ words, ‖phase w‖ ≤ 1) :
    ‖∑ w ∈ words, ∑ s ∈ samples, phase w * ((mass s * residue w s : ℝ) : ℂ)‖ ≤
      ∑ w ∈ words, |∑ s ∈ samples, mass s * residue w s| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro w hw
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, Complex.norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (hphase w hw)

end AllScalesEPSElliott.DirectedSpectral
