import Conjectures.Goldbach.GmxRoughFifthMass.TailDistribution
import Conjectures.Goldbach.GmxRoughFifthMass.TailIntegral
import Conjectures.Goldbach.GmxRoughFifthMass.PrimeCells

/-!
Diagonal charge for reciprocal weights.

Write H = 2.37 A. The substitution u = (H/y - 1) / 2 reverses each
prime cell and changes the density C/y² to the constant 2C/H.
The prime uses the smaller value of the excess at the right endpoint in u.
-/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Tail
open Real Finset Products Atoms

def rowCut (L : ℝ) (q : ℕ) := (237/100 * A L - t q) / 2

def tailArg (L y : ℝ) := (237/100 * A L / y - 1) / 2

/-- A certified lower bound on the sum used to normalize the reciprocal weights. -/
def denominator (L : ℝ) (q : ℕ) := F (tailArg L (t q)) / V q

def diagonal (L : ℝ) (q : ℕ) := 1 / (((q : ℝ) - 1) * denominator L q)

variable {L y : ℝ} {n q : ℕ}

lemma tailArg_eq (L : ℝ) (q : ℕ) : tailArg L (t q) = rowCut L q / t q := by
  have ht := t_pos q
  unfold tailArg rowCut
  field_simp

lemma tailArg_lower (hy : 0 < y) (ha : y ≤ A L) : 685/1000 ≤ tailArg L y := by
  rw [tailArg, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_sub_iff_add_le,
    le_div_iff₀ hy]
  linarith

theorem denominator_pos (ht : t q ≤ A L) : 0 < denominator L q :=
  div_pos (F_pos (lt_of_lt_of_le (by norm_num) (tailArg_lower (t_pos q) ht))) (V_pos q)

theorem denominator_le (L : ℝ) (q : ℕ) :
    denominator L q ≤ ∑ s ∈ truncated q (rowCut L q), 1 / Rows.c s := by
  rw [denominator, tailArg_eq]
  exact reciprocal_lower _ _

/-- Separate the exact survival loss from the excess caused by truncation. -/
lemma diagonal_eq (L : ℝ) (q : ℕ) :
    diagonal L q = g q * V q + g q * V q * excess (tailArg L (t q)) := by
  simp only [diagonal, denominator, g, excess, div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- The right edge of the last cell is included, even at a fifth power. -/
theorem excess_sum (hn : 0 < n) (hl : 800 ≤ log (n : ℝ)) :
    (∑ q ∈ Sieve.moduli n, g q * V q * excess (tailArg (log n) (t q))) ≤
      2*C / (237/100 * A (log n)) * (756/1000) := by
  let H := 237/100 * A (log n)
  let P := fun y => -excessIntegral (tailArg (log n) y)
  have ha := endT_le_A hn (by linarith [log_transition])
  have hc : C ≤ endT n := by rw [endT_eq hn]; exact C_le_t _
  have hend : endT n < H := by unfold H; linarith [endT_pos n]
  have hH := (endT_pos n).trans hend
  calc
    _ ≤ ∑ q ∈ Sieve.moduli n, (2*C/H) * (P (t (q+1)) - P (t q)) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨h3,hp,_⟩ := mem_moduli.mp hq
      rw [gV_mass h3 hp]
      simp only [P, neg_sub_neg]
      exact scaled_excess_rectangle C_pos.le (t_pos q) (t_lt_succ h3 hp).le
        ((t_succ_le_endT hq).trans_lt hend)
    _ = 2*C/H * (P (endT n) - P C) := by rw [← mul_sum, sum_cells hn P]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (mul_nonneg (by norm_num) C_pos.le) hH.le)
      simp only [P, neg_sub_neg]
      exact (sub_le_self _ (excessIntegral_bounds (tailArg_lower (endT_pos n) ha)).1).trans
        (excessIntegral_bounds (tailArg_lower C_pos (hc.trans ha))).2

/-- The retained main term after all diagonal charges. -/
theorem retained_main (hn : 0 < n) (hl : 800 ≤ log (n : ℝ)) :
    main (756/1000) / log n ≤ 1 - ∑ q ∈ Sieve.moduli n, diagonal (log n) q := by
  calc
    _ = (37/10) / log n - 2*C / (237/100 * A (log n)) * (756/1000) := by
      unfold main A C
      ring
    _ ≤ endV n - ∑ q ∈ Sieve.moduli n, g q * V q * excess (tailArg (log n) (t q)) :=
      sub_le_sub (endV_lower hn (by linarith [log_transition])) (excess_sum hn hl)
    _ = _ := by
      simp only [diagonal_eq, sum_add_distrib, sum_gV hn]
      ring

end Conjectures.Goldbach.GmxRoughFifthMass.Tail
