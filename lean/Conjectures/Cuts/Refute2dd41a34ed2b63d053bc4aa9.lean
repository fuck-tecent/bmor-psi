import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Conjectures.Cuts.Refute2dd41a34ed2b63d053bc4aa9.Erdos188Geo16

/- Closure of the abstract coordinate theorem over the complex plane. -/

namespace Erdos188.ComplexBridge
open Mixed.Coordinates

def coords (z : ℂ) : Pt ℝ := (z.re, z.im)
def decode (p : Pt ℝ) : ℂ := ⟨p.1, p.2⟩

theorem completeReal : Complete ℝ := by
  intro P hn hb
  let S : Set ℝ := {x | P x}
  have hS : S.Nonempty := hn
  obtain ⟨m, hm⟩ := hb
  have hB : BddAbove S := by
    refine ⟨m, ?_⟩
    intro x hx
    exact hm x hx
  exact ⟨sSup S, fun x hx => le_csSup hB hx, fun _ hy => exists_lt_of_lt_csSup hS hy⟩

theorem coordinateNormOne (z : ℂ) : ‖z‖ = 1 ↔ ‖z‖ ^ 2 = 1 := by
  constructor
  · intro h
    rw [h, one_pow]
  · intro h
    have h₁ : (‖z‖ - 1) * (‖z‖ + 1) = 0 := by
      rw [sub_mul, mul_add, one_mul, mul_one, ← pow_two, h, add_comm (1 : ℝ), sub_self]
    have h₂ : 0 < ‖z‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg z) one_pos
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right (ne_of_gt h₂))

theorem coordinateNormSquared (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  linarith only [Complex.sq_norm_sub_sq_re z]

noncomputable def complexChart : Prelim.Chart ℂ ℝ where
  toPt := coords
  fromPt := decode
  left z := by cases z; rfl
  right p := by cases p; rfl
  distance := dist
  length z := ‖z‖
  step z d i := z + (i : ℂ) * d
  distance_one z w := by
    simp only [dist_eq_norm, coordinateNormOne, coordinateNormSquared, Complex.sub_re,
      Complex.sub_im, coords, sqd]
  length_one z := by
    simp only [coordinateNormOne, coordinateNormSquared, coords, norm2]
  step_coords z d i := by
    simp [coords, window, Complex.mul_re, Complex.mul_im]

end Erdos188.ComplexBridge

theorem Conjectures.Cuts.Refute2dd41a34ed2b63d053bc4aa9 : ¬ (
letI := Classical.propDecidable;
let s : Set ℕ := { k : ℕ | 1 ≤ k ∧ ∃ blue : Set ℂ,
    (Set.univ \ blue).Pairwise (fun p q => dist p q ≠ 1) ∧
      ¬ ∃ z d : ℂ, ‖d‖ = 1 ∧ ∀ i : ℕ, i < k → z + (i : ℂ) * d ∈ blue };
8 ∈ s
) := by
  intro h
  obtain ⟨n, blue, pairs, line⟩ := h
  apply Erdos188.Radius.no_eight Erdos188.ComplexBridge.complexChart
    Erdos188.ComplexBridge.completeReal
  refine ⟨n, (fun z : ℂ => z ∈ blue), ?_, line⟩
  intro x hx y hy ne
  exact pairs ⟨Set.mem_univ x, hx⟩ ⟨Set.mem_univ y, hy⟩ ne
