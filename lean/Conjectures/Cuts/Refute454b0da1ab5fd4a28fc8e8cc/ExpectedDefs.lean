import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.Base
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigDefs

namespace TFI

noncomputable section

variable {q : ℕ} [Fact q.Prime]

def c (N : ℕ) : ZMod q := ((N : ZMod q) / 2)^2

def coord (N : ℕ) (x : ZMod q) := (x - (N : ZMod q) / 2)^2

def C (N : ℕ) (z : ZMod q) : ℝ :=
  (((S N).filter fun x : ℕ => coord N (x : ZMod q) = z).card : ℝ)

theorem coord_prod (hq : q ≠ 2) (N : ℕ) (x : ZMod q) :
    x * ((N : ZMod q) - x) = c N - coord N x := by
  have h2 : (2 : ZMod q) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hq)
  unfold c coord
  field_simp
  ring

theorem coord_eq_iff (hq : q ≠ 2) (N : ℕ) (x y : ZMod q) :
    coord N x = coord N y ↔ x = y ∨ (N : ZMod q) = x + y := by
  have h : coord N x - coord N y = (x - y) * (x + y - N) := by
    linear_combination coord_prod hq N x - coord_prod hq N y
  rw [← sub_eq_zero, h, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact or_congr Iff.rfl eq_comm

theorem coord_eq_c (hq : q ≠ 2) (N : ℕ) (x : ZMod q) :
    coord N x = c N ↔ x = 0 ∨ (N : ZMod q) = x := by
  rw [eq_comm, ← sub_eq_zero, ← coord_prod hq N x, mul_eq_zero, sub_eq_zero]

end

end TFI
