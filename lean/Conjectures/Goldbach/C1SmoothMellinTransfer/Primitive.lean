import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Upper
import Conjectures.Goldbach.C1SmoothMellinTransfer.Trivial

open Finset Filter Topology MeasureTheory Real GoldbachR581
open scoped Classical
noncomputable section
namespace SmoothCOne


variable {q N m : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
  {w : ℝ → ℝ} {H T : ℝ}

def center (q : ℕ) (L : ℝ) : ℂ := if q = 1 then (rt L:ℂ) else 0
def clipped (m : ℕ) (w : ℝ → ℝ) (H : ℝ) (χ : DirichletCharacter ℂ q) :=
  mangoldtSum χ (tri m w (H^200)) / (rt (H^200):ℂ)

lemma three_errors (a b c x y : ℂ) :
    ‖a - b - c - (x-y)‖ ≤ ‖a-x‖ + ‖b‖ + ‖c-y‖ := by
  rw [show a - b - c - (x-y) = (a-x)-b-(c-y) by ring]
  exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)

lemma Stage.pole_case (s : Stage w N m H T) (q : ℕ) :
    ‖(if q = 1 then laplaceTransform (tri m w (H^200)) 1 else 0) / (rt (H^200):ℂ) -
      center q (H^200)‖ ≤ 1/H^9000 := by
  have hp := s.pos
  rw [center]
  split
  · exact s.pole_err
  · rw [zero_div,sub_zero,norm_zero];positivity

set_option maxRecDepth 4096 in
theorem Stage.primitive (s : Stage w N m H T) (hr : Hyp) (hc : χ.IsPrimitive) (hq : q ≤ N) :
    ‖clipped m w H χ - (center q (H^200) - short N m w T χ)‖ ≤ 1/H^3400 := by
  have hp := s.pos
  have hL : 0 < H^200 := by positivity
  rw [clipped,mangoldtSum_eq_full_zero_sums hc (s.valid.tri_smooth m _)
    (tri_supp m w hL) (by positivity),sub_div,sub_div]
  refine (three_errors ..).trans ?_
  refine (add_le_add (add_le_add (s.pole_case q) (s.trivial_estimate χ))
    (s.critical_estimate hr hc hq)).trans ?_
  exact (add_le_add_left (s.invsum (k:=8000) (by decide) (by decide)) _).trans
    (s.invsum (by decide) (by decide))

end SmoothCOne
