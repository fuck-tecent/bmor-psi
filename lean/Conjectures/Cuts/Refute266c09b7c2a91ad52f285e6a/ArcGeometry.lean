import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SignedArcs

theorem separated_rational_centres {q r : ℚ} (h : q ≠ r) :
    1 / ((q.den : ℝ)*(r.den : ℝ)) ≤ |(q : ℝ) - (r : ℝ)| := by
  have hdq : 0 < (q.den : ℝ) := by exact_mod_cast q.pos
  have hdr : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
  have hi : (q.num * (r.den : ℤ) - r.num * (q.den : ℤ)) ≠ 0 := by
    intro he
    apply h
    have eqc := sub_eq_zero.mp he
    have eqr : (q.num : ℝ) * (r.den : ℝ) = (r.num : ℝ) * (q.den : ℝ) := by
      exact_mod_cast eqc
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_def, Rat.cast_def, div_eq_div_iff hdq.ne' hdr.ne']
    exact eqr
  have hI : (1 : ℤ) ≤ |q.num * (r.den : ℤ) - r.num * (q.den : ℤ)| :=
    (Int.add_one_le_iff).2 (abs_pos.mpr hi)
  have hR : (1 : ℝ) ≤ |(q.num : ℝ) * (r.den : ℝ) - (r.num : ℝ) * (q.den : ℝ)| := by
    exact_mod_cast hI
  have heq : (q : ℝ) - (r : ℝ) =
      ((q.num : ℝ) * (r.den : ℝ) - (r.num : ℝ) * (q.den : ℝ)) /
        ((q.den : ℝ) * (r.den : ℝ)) := by
    rw [Rat.cast_def, Rat.cast_def]
    field_simp
  rw [heq, abs_div, abs_of_pos (mul_pos hdq hdr)]
  exact div_le_div_of_nonneg_right hR (mul_nonneg hdq.le hdr.le)

theorem disjoint_enlarged_rational_arcs {q r : ℚ} (hqr : q ≠ r)
    {X P x : ℝ} (hX : 0 < X) (hsep : 2*P*((q.den : ℝ)+(r.den : ℝ)) < X)
    (hq : |x - (q : ℝ)| ≤ 2*P/((q.den : ℝ)*X))
    (hr : |x - (r : ℝ)| ≤ 2*P/((r.den : ℝ)*X)) : False := by
  have hdq : 0 < (q.den : ℝ) := by exact_mod_cast q.pos
  have hdr : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
  have he := separated_rational_centres hqr
  have htriangle : |(q : ℝ) - (r : ℝ)| ≤ |x - (q : ℝ)| + |x - (r : ℝ)| := by
    simpa [abs_sub_comm (q : ℝ) x] using abs_sub_le (q : ℝ) x (r : ℝ)
  have hb := (he.trans htriangle).trans (add_le_add hq hr)
  have h1 := (div_le_iff₀ (mul_pos hdq hdr)).1 (show
    (1 : ℝ) / ((q.den : ℝ)*(r.den : ℝ)) ≤
      (2*P*((q.den : ℝ)+(r.den : ℝ)) / X) / ((q.den : ℝ)*(r.den : ℝ)) from by
        convert hb using 1
        field_simp
        ring)
  have h2 : (1 : ℝ) ≤ 2*P*((q.den : ℝ)+(r.den : ℝ))/X := by
    simpa [div_mul_cancel₀ _ (mul_pos hdq hdr).ne'] using h1
  exact (not_le_of_gt hsep) (by simpa using (le_div_iff₀ hX).1 h2)

end SignedArcs
