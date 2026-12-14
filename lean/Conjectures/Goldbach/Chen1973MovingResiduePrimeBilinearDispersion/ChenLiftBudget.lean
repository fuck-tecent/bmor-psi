import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
open Finset
namespace ChenMoving

theorem lift_totient_budget {X : ℝ} {Q : ℕ} (hX : 1 ≤ Real.log X) (hQ : (Q:ℝ) ≤ X) :
    (∑ t ∈ Icc 1 Q, (1:ℝ)/(t.totient:ℝ)) ≤ 2*Real.exp 1*Real.log X := by
  rcases eq_or_ne Q 0 with h0 | h0
  · subst Q
    simp only [Icc_eq_empty_of_lt (by decide : 0<1),sum_empty]
    exact mul_nonneg (by positivity) (by linarith)
  · have hpos : 1≤Q := Nat.one_le_iff_ne_zero.mpr h0
    have hlog := Real.log_le_log (show 0<(Q:ℝ) by exact_mod_cast hpos) hQ
    calc
      _ ≤ Real.exp 1*(1+Real.log (Q:ℝ)) := ExceptionalModuli.sum_inv_totient_le Q hpos
      _ ≤ Real.exp 1*(2*Real.log X) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
      _ = _ := by ring

end ChenMoving
