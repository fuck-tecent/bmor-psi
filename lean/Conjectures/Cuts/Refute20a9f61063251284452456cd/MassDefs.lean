import Conjectures.Cuts.Refute20a9f61063251284452456cd.Budget
import Conjectures.Cuts.Refute20a9f61063251284452456cd.Decode
import Conjectures.Cuts.Refute20a9f61063251284452456cd.SmoothMean

noncomputable section
namespace Shift20.Dir
open MeasureTheory Finset

def lo (m K P H : ℕ) (u : ℝ) (j : ℕ) := eval K (piece m H (low m P u j))
def hi (m K P H : ℕ) (u : ℝ) (j : ℕ) := eval K (piece m H (high m P u j))
def other (m K R P : ℕ) (u : ℝ) := eval K (rest R (mid m P u))
def saved (m K X R P H : ℕ) (u y : ℝ) :=
  Energy.retain m u (Shift18.F X y) (other m K R P u y)
    (fun j => lo m K P H u j y) (fun j => hi m K P H u j y)
def cost (m K X R P H : ℕ) (u : ℝ) (j : ℕ) (y : ℝ) :=
  Energy.debit m j u (Shift18.F X y) (lo m K P H u j y)
    (hi m K P H u j y) (other m K R P u y)

variable {m K X R P H j : ℕ} {u C s : ℝ}

theorem Budget.decode (h : Budget m K X R P H u C) (hj : j < m) :
    Decode m K X H R (low m P u j) (high m P u j) :=
  Dir.decode h.size ((low_subset m P j u).trans (band_mono h.hu (by omega : j ≤ m-1)))
    ((high_subset m P j u).trans sdiff_subset)

theorem eval_cont (K : ℕ) (f : ArithmeticFunction ℂ) : Continuous (eval K f) := poly_cont K f

theorem mean_bound {K : ℕ} (hk : 100 ≤ K) (f : ArithmeticFunction ℂ) :
    (∫ y in box K, ‖eval K f y‖^2) ≤ 200 * K * diagonal K f := by
  refine le_trans ?_ (poly_mean_interval K f (-625/100*K) (by omega))
  exact setIntegral_mono_set ((poly_cont K f).norm.pow 2).integrableOn_Icc
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ (Set.Icc_subset_Icc le_rfl
      (by linarith [Nat.cast_nonneg (α:=ℝ) K])))

theorem saved_cont (m K X R P H : ℕ) (u : ℝ) : Continuous (saved m K X R P H u) := by
  have hc : Continuous (fun y : ℝ => Shift18.F X y) := by
    have h : (fun y : ℝ => Shift18.F X y) = poly X (fun _ => 1) := by
      ext y : 1
      simp [poly, Shift18.F]
    rw [h]
    exact poly_cont _ _
  exact Energy.retain_cont m u hc (eval_cont _ _) (fun _ => eval_cont _ _) (fun _ => eval_cont _ _)

theorem cost_cont (m K X R P H : ℕ) (u : ℝ) (j : ℕ) :
    Continuous (cost m K X R P H u j) := by
  have hc : Continuous (fun y : ℝ => Shift18.F X y) := by
    have h : (fun y : ℝ => Shift18.F X y) = poly X (fun _ => 1) := by
      ext y : 1
      simp [poly, Shift18.F]
    rw [h]
    exact poly_cont _ _
  have hl : Continuous (lo m K P H u j) := eval_cont _ _
  have hh : Continuous (hi m K P H u j) := eval_cont _ _
  have hr : Continuous (other m K R P u) := eval_cont _ _
  have hd := ((hl.pow m).mul (hh.pow m)).mul hr
  exact (((hc.sub hd).norm.pow 2).add (((hd.mul hr).norm.pow 2).div_const _)).add
    (((hd.mul hl).norm.pow 2).div_const _)

end Shift20.Dir
