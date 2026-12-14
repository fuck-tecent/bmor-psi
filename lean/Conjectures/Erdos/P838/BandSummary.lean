import Conjectures.Erdos.P838.BandData
import Conjectures.Erdos.P838.BandHeight

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

theorem bandCount_le {P : Finset Pt} (hP : P.Nonempty) {step : ℝ} (hs : 0 < step) :
    (bandCount P step : ℝ) ≤ bandTotal P / step + 1 :=
  (Nat.ceil_lt_add_one (div_nonneg (bandTotal_nonneg hP) hs.le)).le

def BandData.anchor {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w) : Pt :=
  d.nonempty.choose

theorem BandData.anchor_mem {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w) :
    d.anchor ∈ S := d.nonempty.choose_spec

def BandData.aBudget {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w) (r : ℕ) : ℝ :=
  capBudget P d.anchor (breakAt P step r) (breakAt P step (r+1)) w

def BandData.cBudget {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w) (r : ℕ) : ℝ :=
  cupBudget P d.anchor (breakAt P step r) (breakAt P step (r+1)) w

theorem BandData.aBudget_nonneg {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    (r : ℕ) : 0 ≤ d.aBudget r :=
  capBudget_nonneg (d.sub d.anchor_mem) (breakAt_mono P d.step_pos.le (Nat.le_succ r)) d.width_pos.le

theorem BandData.cBudget_nonneg {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    (r : ℕ) : 0 ≤ d.cBudget r :=
  cupBudget_nonneg (d.sub d.anchor_mem) (breakAt_mono P d.step_pos.le (Nat.le_succ r)) d.width_pos.le

theorem BandData.budget_le {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    (r : ℕ) : d.aBudget r + d.cBudget r ≤ step + 4*w := by
  rw [BandData.aBudget, BandData.cBudget, sum_band_budget]
  exact add_le_add_left (breakAt_incr_le P d.step_pos.le r) _

theorem sum_range_telescoping_real (u : ℕ → ℝ) (ε : ℝ) (q : ℕ) :
    ∑ r ∈ range q, (u (r+1) - u r + ε) = u q - u 0 + q*ε := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

theorem BandData.budgets_sum {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w) :
    ∑ r ∈ range (bandCount P step), (d.aBudget r + d.cBudget r) =
      bandTotal P + 4*w*(bandCount P step) := by
  simp_rw [BandData.aBudget, BandData.cBudget, sum_band_budget]
  rw [sum_range_telescoping_real, breakAt_end P d.step_pos, breakAt_zero (d.nonempty.mono d.sub)]
  ring

def bandHeightBound (step ell w : ℝ) : ℕ := 2 ^ (⌈(step + 4*w)/ell⌉₊ + 1)^2

theorem BandData.height_bound {P S T : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w)
    (hTS : T ⊆ S) {r : ℕ} (hr : r < bandCount P step)
    (hT : ∀ a ∈ T, ∀ b ∈ T, x a < x b →
      OnBand P (breakAt P step r) (breakAt P step (r+1)) a b) :
    T.card ≤ bandHeightBound step ell w := by
  let k := ⌈(step + 4*w)/ell⌉₊ + 1
  have hk : (step + 4*w)/ell < k := by
    have hc := Nat.le_ceil ((step + 4*w)/ell)
    dsimp [k]
    push_cast
    linarith
  have hell : 0 < ell := d.width_pos.trans d.width_lt
  have hA : d.aBudget r / ell < k :=
    (div_le_div_of_nonneg_right ((le_add_of_nonneg_right (d.cBudget_nonneg r)).trans (d.budget_le r)) hell.le).trans_lt hk
  have hC : d.cBudget r / ell < k :=
    (div_le_div_of_nonneg_right ((le_add_of_nonneg_left (d.aBudget_nonneg r)).trans (d.budget_le r)) hell.le).trans_lt hk
  have h := band_height_le d.regular d.sub hTS (d.width r hr.le) (d.width (r+1) hr) hell d.width_lt
    d.anchor_mem hA hC (fun _ ha _ hb hab => d.gap_lower ha hb hab) hT
  simpa [bandHeightBound, k, pow_two] using h

theorem BandData.size_log {P S : Finset Pt} {step ell w : ℝ} (d : BandData P S step ell w) :
    Real.log P.card ≤ Real.log S.card + ell + Real.log (bandTotal P+2) +
      bandCount P step * Real.log (binCount step w) := by
  have hP := d.nonempty.mono d.sub
  have hD := bandTotal_nonneg hP
  have hPpos : 0 < (P.card : ℝ) := by exact_mod_cast card_pos.mpr hP
  have hSpos : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr d.nonempty
  have hE : 1 ≤ Real.exp ell := Real.one_le_exp (d.width_pos.trans d.width_lt).le
  have hK : 0 < (thinningCount P ell : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (mul_pos (by linarith : 0 < bandTotal P+1) (Real.exp_pos ell))
  have hKK : (thinningCount P ell : ℝ) ≤ (bandTotal P+2) * Real.exp ell := by
    have h := Nat.ceil_lt_add_one (mul_nonneg (by linarith : 0 ≤ bandTotal P+1) (Real.exp_nonneg ell))
    unfold thinningCount
    nlinarith
  have hB : 0 < (binCount step w : ℝ) := by
    exact_mod_cast (show 0 < binCount step w by unfold binCount; omega)
  have hL := Real.log_le_log hK hKK
  rw [Real.log_mul (by linarith) (Real.exp_ne_zero ell), Real.log_exp] at hL
  have hSize : (P.card : ℝ) ≤ (thinningCount P ell : ℝ) *
        (binCount step w : ℝ)^(bandCount P step) * (S.card : ℝ) := by exact_mod_cast d.size
  have hlog := Real.log_le_log hPpos hSize
  rw [Real.log_mul (mul_ne_zero hK.ne' (pow_ne_zero _ hB.ne')) hSpos.ne',
    Real.log_mul hK.ne' (pow_ne_zero _ hB.ne'), Real.log_pow] at hlog
  linarith

end Erdos838
