import Conjectures.Goldbach.BealFourHeight.Powers
import Conjectures.Goldbach.BealFourHeight.Repair
import Conjectures.Goldbach.BealFourHeight.Move
import Conjectures.Goldbach.BealFourHeight.Realize

open OAI.NumberTheory.Transcendence.Arith.Scl
/-
Adapted from OpenAI/math (Apache License 2.0, https://github.com/openai/math).
Regrouped for version 4.36.0, with explicit instances and arithmetic proofs.
-/
-- Effective/Fold/SimultaneousTransport.lean
section
namespace OAI.NumberTheory.ABC.Effective.Fold

set_option maxRecDepth 10500 in
set_option maxHeartbeats 1500000 in
theorem simultaneous_transport : SimultaneousTransport := by
  intro p P y str hy small cong
  obtain ⟨r⟩ := plan p
  obtain ⟨low, high⟩ := r.bounds.2.2.2.2.2
  have two : 2 ≤ p.X :=
    ((by norm_num : (2:ℝ) ≤ 10^10).trans p.s_lo).trans (p.s_le_k.trans p.k_le_X)
  have pad : r.pad ≤ p.X ^ 101 := by
    rw [pow_succ']
    exact high.trans (mul_le_mul_of_nonneg_right two (pow_nonneg p.X_pos.le _))
  obtain ⟨b⟩ := exists_pad p P str low pad
  exact r.realize b (expand p (b.canMove str)) y hy small cong

end OAI.NumberTheory.ABC.Effective.Fold
end
