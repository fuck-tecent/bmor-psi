import Conjectures.Goldbach.GmxRoughFifthMass.LogSupport
import Conjectures.Goldbach.GmxRoughFifthMass.PrimeCells
import Conjectures.Goldbach.GmxRoughFifthMass.TailAnalytic

/-!
Off-diagonal charge for the truncated rows.

The cutoff absorbs the log of the row prime. Squaring the bound for
the cost of a support leaves a factor exp (-t q) at most twice the hit
probability g q. The final product controls the sum of these probabilities.
-/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Tail
open Real Finset Products

def logBudget (L : ℝ) := 11/20 * L + 6

def offRow (L : ℝ) (q : ℕ) :=
  principal L * logBudget L * exp ((237/100 * A L - t q) / 2) ^ 2

variable {L : ℝ} {n q : ℕ}

lemma logBudget_nonneg (hl : 0 ≤ L) : 0 ≤ logBudget L := by
  unfold logBudget
  positivity

/-- Uniform logarithmic bound on each allowed support. -/
theorem log_row_le (hl : 0 ≤ L) (h3 : 3 ≤ q) (hp : q.Prime)
    {s : Finset ℕ} (hs : s ∈ Rows.supports q)
    (hk : log (Rows.c s) ≤ (237/100 * A L - t q) / 2) :
    log ((q : ℝ) * (Rows.d s : ℝ)^2) ≤ logBudget L := by
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr (t_pos q).le)
  rw [Rows.log_qd_sq hp.pos hs, logBudget]
  unfold A at hk
  linarith only [hl, hk, Rows.log_d_le hs, log_q_le h3 hp le_rfl, he, t_pos q]

lemma exp_row_sq (L : ℝ) (q : ℕ) :
    exp ((237/100 * A L - t q) / 2) ^ 2 = exp (237/100 * A L) * exp (-t q) := by
  rw [sq, ← exp_add, ← exp_add]
  congr 1
  ring

/-- Common factor after extracting the hit probability from the row. -/
def offFactor (L : ℝ) := 2 * (31/10) * logBudget L * exp (237/100 * A L - L/2)

theorem offRow_le (hl : 0 ≤ L) (h3 : 3 ≤ q) (hp : q.Prime) :
    offRow L q ≤ offFactor L * g q := by
  have hb := logBudget_nonneg hl
  rw [offRow, exp_row_sq, principal]
  calc
    _ ≤ 31/10 * exp (-(L/2)) * logBudget L * (exp (237/100 * A L) * (2 * g q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (exp_neg_t_le h3 hp) (exp_pos _).le) (by positivity)
    _ = _ := by
      rw [offFactor, sub_eq_add_neg, exp_add]
      ring

theorem off_sum (hn : 0 < n) (hl : 800 ≤ log (n : ℝ)) :
    (∑ q ∈ Sieve.moduli n, offRow (log n) q) ≤ off (log n) := by
  have h0 : 0 ≤ log (n : ℝ) := Real.log_natCast_nonneg n
  have hb := logBudget_nonneg h0
  calc
    _ ≤ ∑ q ∈ Sieve.moduli n, offFactor (log n) * g q := by
      apply sum_le_sum
      intro q hq
      obtain ⟨h3,hp,_⟩ := mem_moduli.mp hq
      exact offRow_le h0 h3 hp
    _ = offFactor (log n) * ∑ q ∈ Sieve.moduli n, g q := (mul_sum _ _ _).symm
    _ ≤ offFactor (log n) * log (log n / (37/10)) :=
      mul_le_mul_of_nonneg_left (sum_g_le_log hn (by linarith [log_transition]))
        (by unfold offFactor; positivity)
    _ = _ := by unfold offFactor logBudget off; ring

end Conjectures.Goldbach.GmxRoughFifthMass.Tail
