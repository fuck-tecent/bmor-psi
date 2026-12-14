import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Count

open Finset Filter Topology MeasureTheory Real
open scoped Classical
noncomputable section
namespace SmoothCOne


variable {H : ℝ} {q : ℕ} [NeZero q]

lemma Big.long_lo (b : Big H) : 2 ≤ H^2000 := b.two.trans (b.hp (by decide))

lemma Big.high_log (b : Big H) (hq : log (q:ℝ) ≤ H^200)
    {X : ℝ} (hx : 2 ≤ X) (hh : X ≤ H^2000) :
    8*(log ((q:ℝ)*X)+6) ≤ H^202 := by
  have hp := b.pos
  have h := b.logprod hq (lt_of_lt_of_le (by norm_num) hx) hh
  have h6 : 6 ≤ H^201 := (le_trans (by norm_num) b.huge).trans (b.hp (by decide))
  calc
    _ ≤ 8*(H^201+H^201) := mul_le_mul_of_nonneg_left (add_le_add h h6) (by norm_num)
    _ = 16 * H^201 := by ring
    _ ≤ H^201*H := by rw [mul_comm];gcongr;exact le_trans (by norm_num) b.huge
    _ = _ := (pow_succ _ 201).symm

theorem Big.high_sum (b : Big H) {χ : DirichletCharacter ℂ q} (hc : χ.IsPrimitive)
    (hq : log (q:ℝ) ≤ H^200) (f : ℂ → ℂ)
    (hf : ∀ z, f z ≠ 0 → z.re = 1/2 ∧ H^2000 ≤ |z.im| ∧
      ‖f z‖ ≤ H^24 * ((analyticOrderNatAt χ.LFunction z:ℝ) / |z.im|^3)) :
    Summable f ∧ ‖∑' z, f z‖ ≤ 1/H^3774 := by
  have hp := b.pos
  obtain ⟨hi,hu⟩ := GoldbachZeroCount.primitive_tsum_tail_norm_bound χ hc b.long_lo
    (show 0 ≤ H^24 by positivity) (fun z => ‖f z‖)
    (fun z => norm_nonneg _) (fun z hz => hf z (norm_ne_zero_iff.mp hz))
  refine ⟨hi.of_norm,(norm_tsum_le_tsum_norm hi).trans (hu.trans ?_)⟩
  calc
    _ ≤ H^24 * (H^202 / (H^2000)^2) := by gcongr;exact b.high_log hq b.long_lo le_rfl
    _ = _ := by field_simp

end SmoothCOne
