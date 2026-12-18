import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedCompensationFrequency
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingAmplitudeLiveHarmonic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailBroadPriorBalance
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailPairDeletion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseIntegerExpansion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularTemplate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialSelectedPrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BalancedHalfInitialStatistic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSelectedInitialFullEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOriginalPrimeStatisticBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityKernelLineBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedAnchorBudget

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedProductBudget.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

theorem eventual_tailDefectBudget_nonneg (a C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ X : ℝ,
      Real.exp ((4 / 100 : ℝ) * L) ≤ X → 0 ≤ tailDefectBudget a C X := by
  let K := 4 * C + 4 * Real.log 2 + 2 * Real.log 4 / a
  filter_upwards [eventually_ge_atTop (-5 * K / 4)] with L hL X hX
  have hx : 0 < X := (Real.exp_pos _).trans_le hX
  have hl := (Real.le_log_iff_exp_le hx).mpr hX
  dsimp only [tailDefectBudget, K] at *
  linarith

theorem eventual_selected_product_budgets (a C : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hfreq : 2 * (704 * tailCellLinearRate a C + 26) ≤ (k : ℝ) ^ 3)
    (hrigid : 80 * (256 * tailCellLinearRate a C + 9) ≤ (k : ℝ) ^ 4) :
    ∀ᶠ L : ℝ in atTop, ∀ X : ℝ,
      Real.exp ((4 / 100 : ℝ) * L) ≤ X → X ≤ Real.exp L →
      0 ≤ tailDefectBudget a C X ∧
      256 * tailDefectBudget a C X + 9 ≤ (spectatorBulkCount k L : ℝ) / 40 ∧
      ∀ n ≤ k,
        (6 + 4 * k) * (64 * tailDefectBudget a C X + 1) +
          2 * ((3 + 2 * k : ℕ) + 3) + n * (256 * tailDefectBudget a C X + 9) ≤
            (spectatorBulkCount k L : ℝ) := by
  filter_upwards [eventual_tailDefectBudget_nonneg a C, eventually_ge_atTop (1 : ℝ)]
    with L hD hL X hXlo hXhi
  have hx : 0 < X := (Real.exp_pos _).trans_le hXlo
  have hD0 := hD X hXlo
  have hDhi := tailDefectBudget_linear a C L X hL hx hXhi
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk4 : (2 : ℝ) ^ 4 ≤ (k : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hk2 4
  have hscale : 4 ≤ (k : ℝ) ^ 4 * L := by
    nlinarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ (k : ℝ) ^ 4 by positivity)]
  have hhalf := spectatorBulkCount_half k L hscale
  refine ⟨hD0, ?_, fun n hn => ?_⟩
  · have he : 256 * tailDefectBudget a C X + 9 ≤
        (256 * tailCellLinearRate a C + 9) * L := by nlinarith only [hDhi, hL]
    have hs := mul_le_mul_of_nonneg_right hrigid (show 0 ≤ L by linarith)
    nlinarith only [he, hs, hhalf]
  · exact moving_cell_frequency_rounding_budget k n (tailCellLinearRate a C)
      (tailDefectBudget a C X) L hk hn hD0 hL hDhi hfreq hscale

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedProductSchedule.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped BigOperators

theorem movingProductExponent_gap_of_constant_tail (T : ℕ → ℝ) (W t : ℝ) (k : ℕ)
    (hbefore : ∀ n < k, 2 * T n ≤ movingProductExponent T W n)
    (htail : ∀ n, k ≤ n → T n = t)
    (hbase : 2 * t ≤ movingProductExponent T W k) :
    ∀ n, 2 * T n ≤ movingProductExponent T W n := by
  have hb : ∀ n, k ≤ n → 2 * t ≤ movingProductExponent T W n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hbase
    | succ n hn ih =>
      rw [movingProductExponent, htail n hn]
      linarith
  intro n
  by_cases hn : n < k
  · exact hbefore n hn
  · rw [htail n (by omega)]
    exact hb n (by omega)

theorem selectedCompensation_pivot_tail (centers : List ℕ) (G : ℝ) (n : ℕ)
    (hn : centers.length ≤ n) :
    movingCellPivotExponent (fun _ => G) (selectedCompensationCenter centers) n = G - 1 := by
  simp [movingCellPivotExponent, selectedCompensationCenter, List.drop_eq_nil_of_le hn]

theorem selectedCompensation_pivot_nonneg (centers : List ℕ) (G : ℝ) (hG : 1 ≤ G)
    (n : ℕ) :
    0 ≤ movingCellPivotExponent (fun _ => G) (selectedCompensationCenter centers) n := by
  simp only [movingCellPivotExponent, selectedCompensationCenter, add_sub_cancel_right]
  positivity


theorem selectedCompensation_product_gaps
    {A B : Set ℕ} {N hi : ℕ} {a C L X G J W E : ℝ} {D : Finset ℕ}
    {centers : List ℕ} (k : ℕ) (BD Bz : ℝ)
    (hcenters : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L X hi D (w / 4) j) centers
      (movingCompensationTargets J (movingCompensationGaps k BD Bz L)))
    (hW : |W - (2 * G + J +
      (movingCompensationTargets J (movingCompensationGaps k BD Bz L)).sum)| ≤ E)
    (hbudget : E + k * (256 * tailDefectBudget a C X + 9) ≤
      (spectatorBulkCount k L : ℝ))
    (hD : 0 ≤ tailDefectBudget a C X)
    (hR : 256 * tailDefectBudget a C X + 9 ≤ (spectatorBulkCount k L : ℝ) / 40)
    (hJ : (spectatorBulkCount k L : ℝ) ≤ J)
    (hk : 1 ≤ k) (hBD : 2 ≤ BD) (hBz : 0 ≤ Bz) :
    ∀ n, 2 * movingCellPivotExponent (fun _ => G) (selectedCompensationCenter centers) n ≤
      movingProductExponent
        (movingCellPivotExponent (fun _ => G) (selectedCompensationCenter centers)) W n := by
  let m : ℝ := spectatorBulkCount k L
  let R := 256 * tailDefectBudget a C X + 9
  let ws := movingCompensationTargets J (movingCompensationGaps k BD Bz L)
  let T := movingCellPivotExponent (fun _ => G) (selectedCompensationCenter centers)
  let U := movingTargetPivotExponent G ws
  let Z := 2 * G + J + ws.sum
  have hlen : centers.length = k := by
    simpa only [movingCompensationTargets_length, movingCompensationGaps_length] using
      hcenters.length_eq
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hTU (n : ℕ) (hn : n < k) : |T n - U n| ≤ (2 : ℝ) ^ n * R := by
    exact selectedCompensation_pivot_error hcenters n (by simpa [ws] using hn) G
  have hround (n : ℕ) (hn : n ≤ k) :
      |movingProductExponent T W n - movingProductExponent U Z n| ≤ (2 : ℝ) ^ n * m := by
    have hh := movingProductExponent_rounding_abs T U W Z E R n hW
      (fun j hj => hTU j (hj.trans_le hn))
    have hnk : (n : ℝ) ≤ k := by exact_mod_cast hn
    have he : E + n * R ≤ m := by
      have hh := mul_le_mul_of_nonneg_right hnk hR0
      linarith
    exact hh.trans (mul_le_mul_of_nonneg_left he (by positivity))
  apply movingProductExponent_gap_of_constant_tail T W (G - 1) k
  · intro n hn
    have he := (abs_le.mp (hround n hn.le)).1
    have ht := (abs_le.mp (hTU n hn)).2
    have hg := movingProductExponent_target_gap G J (movingCompensationGaps k BD Bz L) n
      (by simpa using hn)
    change movingProductExponent U Z n - 2 * U n = _ at hg
    have hd : 2 * m ≤ ((movingCompensationGaps k BD Bz L).drop n).headD 0 := by
      have hnmem : ((movingCompensationGaps k BD Bz L).drop n).headD 0 ∈
          movingCompensationGaps k BD Bz L := by
        have hne : (movingCompensationGaps k BD Bz L).drop n ≠ [] := by
          intro hnil
          have hh := congrArg List.length hnil
          simp only [List.length_drop, movingCompensationGaps_length, List.length_nil] at hh
          omega
        rcases he : (movingCompensationGaps k BD Bz L).drop n with _ | ⟨d, ds⟩
        · exact False.elim (hne he)
        · simp only [List.headD_cons]
          exact List.mem_of_mem_drop (a := d) (i := n) (by rw [he]; simp)
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hnmem
      rw [← hi]
      have hr : (0 : ℝ) < 2 ^ (i : ℕ) := by positivity
      have hz : 0 ≤ Real.log ((k : ℝ) ^ 4) := Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hk))
      have hp : 0 ≤ Real.log ((2 : ℝ) ^ (i : ℕ)) :=
        Real.log_nonneg (one_le_pow₀ (by norm_num))
      dsimp only [spectatorStepGap]
      have hcoeff : 2 ≤ BD + Bz * Real.log ((k : ℝ) ^ 4) +
          (2 / 5 : ℝ) * Real.log ((2 : ℝ) ^ (i : ℕ)) := by
        have ht : 0 ≤ Bz * Real.log ((k : ℝ) ^ 4) := mul_nonneg hBz hz
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcoeff hm0
      dsimp only [m] at *
      rw [mul_assoc, mul_div_cancel_left₀ _ hr.ne']
      exact hmul
    have hgap := mul_le_mul_of_nonneg_left hd (show 0 ≤ (2 : ℝ) ^ n by positivity)
    have hsmall := mul_le_mul_of_nonneg_left hR (show 0 ≤ (2 : ℝ) ^ n by positivity)
    change 2 * T n ≤ movingProductExponent T W n
    dsimp only [R, m] at *
    nlinarith only [he, ht, hg, hgap, hsmall, mul_nonneg (show 0 ≤ (2 : ℝ) ^ n by positivity) hm0]
  · intro n hn
    exact selectedCompensation_pivot_tail centers G n (by omega)
  · have he := (abs_le.mp (hround k le_rfl)).1
    have hdrop : ws.drop k = [] := by simp [ws]
    have hu := movingProductExponent_targets G J ws k
    rw [hdrop] at hu
    simp only [List.sum_nil, add_zero] at hu
    change movingProductExponent U Z k = _ at hu
    have hj := mul_le_mul_of_nonneg_left hJ (show 0 ≤ (2 : ℝ) ^ k by positivity)
    dsimp only [m] at he hj
    change 2 * (G - 1) ≤ movingProductExponent T W k
    linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedScheduledCutoffs.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem selected_scheduled_cutoff_data
    {A B : Set ℕ} {N hi top : ℕ} {a C L Y G cb cd width Dlog Bs BD Bz R : ℝ}
    {D : Finset ℕ} {cs : List ℕ} (k : ℕ) (hk : 2 ≤ k)
    (hL : 1 ≤ L) (hY : 0 < Y) (hYupper : Y ≤ Real.exp L)
    (hR : 0 ≤ R) (hdef0 : 0 ≤ tailDefectBudget a C Y)
    (hdef : tailDefectBudget a C Y ≤ R * L)
    (hlarge : 14 * (64 * R + 3) ≤ (k : ℝ) ^ 3)
    (hscale : 4 ≤ (k : ℝ) ^ 4 * L)
    (hcell : 1024 * tailCellLinearRate a C + 52 ≤ (k : ℝ) ^ 4)
    (hcount : (8 + 4 * cs.length : ℕ) ≤ L)
    (hm : 256 ≤ (spectatorBulkCount k L : ℝ))
    (hG : 1 ≤ G) (hcb : 0 ≤ cb) (hD : |Dlog - 2 * cd| ≤ 2)
    (hwidth : width = 2 * ((initialSmallCellList top cs).length + 3))
    (hBs : 0 ≤ Bs) (hBD : 1 ≤ BD) (hBz : 0 ≤ Bz)
    (htop : SelectedSmallTailCell A B N a C L Y hi D
      ((movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L) - 2 * cb) / 6) top)
    (hcs : List.Forall₂
      (fun j t => SelectedSmallTailCell A B N a C L Y hi D (t / 4) j)
      cs (movingCompensationTargets
        (movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L))
        (movingCompensationGaps k BD Bz L))) :
    let m : ℝ := spectatorBulkCount k L
    let T := movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs)
    let W := Y + selectedInitialLogCenter G Y cb cd top cs + width - Dlog
    let V := movingProductNaturalCutoff T W (Y - Dlog) (m / 4)
    Monotone V ∧ Y - Dlog ≤ W ∧
      (∀ n, 0 ≤ movingProductExponent T W n - T n) ∧
      (∀ n ≤ k,
        (V n : ℝ) ≤ Real.exp (movingFrequencyRate (Bs + 1) (BD + 2) Bz ((k : ℝ) ^ 4) n * m) ∧
        ((transferFrequencyRange (V n)).card : ℝ) ≤
          Real.exp (movingFrequencyRate (Bs + 1) (BD + 2) Bz ((k : ℝ) ^ 4) n * m)) := by
  intro m T W V
  have hlen : cs.length = k := by
    simpa only [movingCompensationTargets_length, movingCompensationGaps_length] using hcs.length_eq
  have hDl : 2 * cd - 2 ≤ Dlog := by linarith only [(abs_le.mp hD).1]
  have hDu : Dlog ≤ 2 * cd + 2 := by linarith only [(abs_le.mp hD).2]
  have hwidth0 : 0 ≤ width := by rw [hwidth]; positivity
  have hb := selectedProductExponent_budget_of_cells (G := G) (Y := Y) k (by omega)
    hL hY hYupper hcell hcount hcb hDu hwidth0 hBD hBz htop hcs
  change ∀ n, 2 * T n ≤ movingProductExponent T W n at hb
  have hwin := selected_initial_window_rate k hk hL hR hdef hlarge hscale htop hcs hlen
  have hz : 1 ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
  have hzlog := Real.log_nonneg hz
  have hcenter := (selected_initial_center_bounds k htop hcs).1
  have hcenter0 : 0 ≤ selectedInitialLogCenter G Y cb cd top cs := by
    have hbase0 : 0 ≤ spectatorBaseGap Bs ((k : ℝ) ^ 4) m := by
      unfold spectatorBaseGap
      positivity
    exact hbase0.trans hcenter
  have hzero : W - (Y - Dlog) ≤ spectatorBaseGap (Bs + 1) ((k : ℝ) ^ 4) m := by
    dsimp only [W]
    rw [hwidth]
    dsimp only [spectatorBaseGap, m]
    linarith only [hwin.2]
  refine ⟨movingProductNaturalCutoff_monotone T W (Y - Dlog) (m / 4) hb, ?_, ?_, ?_⟩
  · dsimp only [W]
    linarith
  · intro n
    have ht := selected_cell_pivot_nonneg G hG cs n
    change 0 ≤ T n at ht
    linarith [hb n]
  · intro n hn
    have hsteps : ∀ j < k, movingProductExponent T W j - 2 * T j ≤
        spectatorStepGap (BD + 2) Bz ((k : ℝ) ^ 4) ((2 : ℝ) ^ j) m := by
      intro j hj
      have hh := selectedProductExponent_gap_budget (G := G) (Y := Y) k j hk hj hL hR
        hdef0 hdef hlarge hscale (by linarith) hwidth hDl htop hcs
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
    have hfreq := movingProductFrequency_le_movingCutoff T W (Y - Dlog)
      (Bs + 1) (BD + 2) Bz ((k : ℝ) ^ 4) m k hzero hsteps n hn
    have hVle : V n ≤ movingNaturalCutoff (Bs + 1) (BD + 2) Bz ((k : ℝ) ^ 4) m n :=
      Nat.floor_mono (Real.exp_le_exp.mpr hfreq)
    have hbound := movingNaturalCutoff_frequency_bound (Bs + 1) (BD + 2) Bz
      ((k : ℝ) ^ 4) m n (by linarith) (by linarith) hBz hz (by linarith)
    have hVreal : (V n : ℝ) ≤
        movingNaturalCutoff (Bs + 1) (BD + 2) Bz ((k : ℝ) ^ 4) m n := by exact_mod_cast hVle
    refine ⟨hVreal.trans hbound.1, ?_⟩
    apply le_trans _ hbound.2
    rw [card_transferFrequencyRange, card_transferFrequencyRange]
    exact_mod_cast (show 2 * V n + 1 ≤ 2 * movingNaturalCutoff (Bs + 1) (BD + 2) Bz
      ((k : ℝ) ^ 4) m n + 1 by omega)

theorem selected_scheduled_rigidity_margin
    {A B : Set ℕ} {N hi top : ℕ} {a C L Y G cb cd width Dlog Bs BD Bz : ℝ}
    {D : Finset ℕ} {cs : List ℕ} (k n : ℕ) (hn : n < k)
    (hk : 1 ≤ k) (hm : 64 ≤ (spectatorBulkCount k L : ℝ))
    (hD : Dlog ≤ 2 * cd + 2)
    (herror : 256 * tailDefectBudget a C Y + 9 ≤ (spectatorBulkCount k L : ℝ) / 40)
    (hBD : Bs + 1 ≤ BD) (hBz : 8 ≤ Bz)
    (hcs : List.Forall₂
      (fun j t => SelectedSmallTailCell A B N a C L Y hi D (t / 4) j)
      cs (movingCompensationTargets
        (movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L))
        (movingCompensationGaps k BD Bz L))) :
    let m : ℝ := spectatorBulkCount k L
    let T := movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs)
    let W := Y + selectedInitialLogCenter G Y cb cd top cs + width - Dlog
    (1 / 20 : ℝ) * (2 : ℝ) ^ n * m ≤
      (movingProductExponent T W n - 2 * T n) -
        movingProductFrequencyExponent T W (Y - Dlog) (m / 4) n := by
  intro m T W
  let J := movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L)
  have htotal := moving_protected_and_compensation_total k BD Bz L Y G cd
    (spectatorBaseGap Bs ((k : ℝ) ^ 4) m)
  have hbase : 2 * G + J +
      (movingCompensationTargets J (movingCompensationGaps k BD Bz L)).sum - (Y - 2 * cd) =
      spectatorBaseGap Bs ((k : ℝ) ^ 4) m := by
    change 2 * G + 2 * cd + J +
      (movingCompensationTargets J (movingCompensationGaps k BD Bz L)).sum = _ at htotal
    linarith only [htotal]
  have herr := (abs_le.mp (selectedCompensation_pivot_error hcs n
    (by simpa only [movingCompensationTargets_length, movingCompensationGaps_length] using hn) G)).2
  have hideal := movingProductFrequency_prescribed_margin G J (Y - 2 * cd) Bs BD Bz L k n hn
    T W (256 * tailDefectBudget a C Y + 9) hbase
    (by dsimp only [T, J]; linarith only [herr]) herror hBD hBz
    (one_le_pow₀ (by exact_mod_cast hk)) hm
  rw [movingProductFrequency_gap] at hideal ⊢
  have hroot := Real.sqrt_le_sqrt (show 4 * (m / 4) ≤ 4 * m by dsimp only [m] at *; linarith only [hm])
  have hr : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hr0 : 0 ≤ (2 : ℝ) ^ n := by positivity
  have hs := mul_le_mul_of_nonneg_left hroot hr0
  have hreserve := mul_le_mul_of_nonneg_left hm hr0
  nlinarith only [hideal, hs, hD, hr, hreserve]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledPrimeCutoffs.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped BigOperators

theorem eventual_finite_frequency_band (k N : ℕ) (A : ℕ → ℝ) (β : ℝ) (hβ : 0 < β) :
    ∀ᶠ L : ℝ in atTop, ∀ n ≤ N,
      Real.exp (A n * spectatorBulkCount k L) < Real.exp (Real.exp (β * L)) := by
  have hi (i : Fin (N + 1)) : ∀ᶠ L : ℝ in atTop,
      A i * spectatorBulkCount k L < Real.exp (β * L) := by
    filter_upwards [eventual_polynomial_log_budget (|A i| + 1) ((k : ℝ) ^ 4) β (1 / 2) 1
      (by positivity) (by positivity) hβ (by norm_num), eventually_ge_atTop (0 : ℝ)]
      with L hbound hL
    have hm : 0 ≤ (spectatorBulkCount k L : ℝ) := Nat.cast_nonneg _
    have hh := hbound _ hm (spectatorBulkCount_upper k L hL)
    simp only [pow_one] at hh
    have ha : A i * spectatorBulkCount k L ≤ |A i| * spectatorBulkCount k L :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hm
    have hn : 0 ≤ |A i| := abs_nonneg _
    nlinarith only [hh, ha, hn, hm, Real.exp_pos (β * L)]
  filter_upwards [eventually_all.mpr hi] with L hL n hn
  exact Real.exp_lt_exp.mpr (hL ⟨n, by omega⟩)

theorem eventual_selected_frequency_band (k : ℕ) (Bs BD Bz β : ℝ) (hβ : 0 < β) :
    ∀ᶠ L : ℝ in atTop, ∀ n ≤ k, ∀ V : ℕ → ℕ,
      (V n : ℝ) ≤ Real.exp (movingFrequencyRate (Bs + 1) (BD + 2) Bz ((k : ℝ) ^ 4) n *
        spectatorBulkCount k L) →
      (V n : ℝ) < Real.exp (Real.exp (β * L)) := by
  filter_upwards [eventual_finite_frequency_band k k
    (movingFrequencyRate (Bs + 1) (BD + 2) Bz ((k : ℝ) ^ 4)) β hβ]
    with L hL n hn V hV
  exact hV.trans_lt (hL n hn)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledComparisonCutoffs.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

noncomputable def scheduledComparisonCutoff (L : ℝ) : ℕ :=
  ⌈Real.exp (Real.exp ((2 / 10000 : ℝ) * L))⌉₊

noncomputable def scheduledComparisonPrimeLo (L : ℝ) : ℕ :=
  ⌊Real.exp (Real.exp ((7 / 10000 : ℝ) * L))⌋₊

theorem eventual_scheduled_comparison_cutoffs (k N p₀ : ℕ) (A : ℕ → ℝ) :
    ∀ᶠ L : ℝ in atTop,
      p₀ ≤ scheduledComparisonCutoff L ∧
      scheduledComparisonCutoff L ≤ scheduledComparisonPrimeLo L ∧
      (scheduledComparisonPrimeLo L : ℝ) < Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ∧
      (∀ p : ℕ, Real.exp (Real.exp ((4 / 10000 : ℝ) * L)) ≤ p →
        (p : ℝ) ≤ Real.exp (Real.exp ((6 / 10000 : ℝ) * L)) →
        scheduledComparisonCutoff L ≤ p ∧ p ≤ scheduledComparisonPrimeLo L) ∧
      (∀ n ≤ N, ∀ V : ℕ, (V : ℝ) ≤ Real.exp (A n * spectatorBulkCount k L) →
        V < scheduledComparisonCutoff L ∧ V ≤ scheduledComparisonPrimeLo L) := by
  have hgrow : Tendsto (fun L : ℝ => Real.exp (Real.exp ((2 / 10000 : ℝ) * L))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (by norm_num)))
  filter_upwards [eventual_finite_frequency_band k N A (2 / 10000) (by norm_num),
    eventual_double_exp_integer_margin (2 / 10000) (4 / 10000) (by norm_num) (by norm_num),
    hgrow.eventually (eventually_ge_atTop (p₀ : ℝ)), eventually_gt_atTop (0 : ℝ)]
    with L hfreq hgap hp₀ hL
  have hcpos : 0 < (scheduledComparisonCutoff L : ℝ) := by
    exact_mod_cast (Nat.ceil_pos.mpr (Real.exp_pos _))
  have hc4 : (scheduledComparisonCutoff L : ℝ) ≤
      Real.exp (Real.exp ((4 / 10000 : ℝ) * L)) := by
    dsimp only [scheduledComparisonCutoff]
    linarith
  have h47 : Real.exp (Real.exp ((4 / 10000 : ℝ) * L)) ≤
      Real.exp (Real.exp ((7 / 10000 : ℝ) * L)) :=
    Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by linarith))
  have hcut : scheduledComparisonCutoff L ≤ scheduledComparisonPrimeLo L :=
    Nat.le_floor (hc4.trans h47)
  refine ⟨?_, hcut, ?_, ?_, ?_⟩
  · exact_mod_cast hp₀.trans (Nat.le_ceil _)
  · exact (Nat.floor_le (Real.exp_nonneg _)).trans_lt
      (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by linarith)))
  · intro p hp hpu
    constructor
    · exact_mod_cast hc4.trans hp
    · apply Nat.le_floor
      exact hpu.trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by linarith)))
  · intro n hn V hV
    have hv : (V : ℝ) < scheduledComparisonCutoff L :=
      (hV.trans_lt (hfreq n hn)).trans_le (Nat.le_ceil _)
    have hvNat : V < scheduledComparisonCutoff L := by exact_mod_cast hv
    exact ⟨hvNat, hvNat.le.trans hcut⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledComparisonCounts.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

noncomputable def scheduledComparisonCount (k m : ℕ) : ℕ :=
  2 + 2 ^ k * (10 + 4 * k + m) + 4 * k * 2 ^ k + m

theorem scheduled_comparison_count (k n r m : ℕ) (hn : n ≤ k) (hr : r ≤ 10 + 4 * k)
    (D : Finset ℕ) (outside : List ℕ) (hD : D.card ≤ 2) (hout : outside.length ≤ m) :
    D.card + (Fintype.card (MovingRegularSlot n r m) + 4 * n * 2 ^ n) + outside.length ≤
      scheduledComparisonCount k m := by
  have hp : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hn
  have hslot := Nat.mul_le_mul hp (Nat.add_le_add_right hr m)
  have hi := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hn) hp
  rw [movingRegularSlot_card]
  unfold scheduledComparisonCount
  omega

theorem eventual_scheduled_comparison_count (k : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      (scheduledComparisonCount k (spectatorBulkCount k L) : ℝ) ≤ Real.exp (3 * L) := by
  let X : ℝ := 2 + (2 : ℝ) ^ k * (10 + 4 * k) + 4 * k * (2 : ℝ) ^ k
  let Y : ℝ := (2 : ℝ) ^ k + 1
  let C := X + Y * (k : ℝ) ^ 4
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  filter_upwards [arithmetic_exponent_absorption 0 3 0 C 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with L hbound hL
  have hm := spectatorBulkCount_upper k L (by linarith)
  have hn : (scheduledComparisonCount k (spectatorBulkCount k L) : ℝ) =
      X + Y * spectatorBulkCount k L := by
    simp only [scheduledComparisonCount, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    dsimp only [X, Y]
    ring
  have hCL : C * L ≤ Real.exp (3 * L) := by
    simp only [pow_zero, zero_mul, Real.exp_zero, mul_one, one_mul] at hbound
    linarith
  rw [hn]
  apply le_trans _ hCL
  calc
    _ ≤ X * L + Y * ((k : ℝ) ^ 4 * L) :=
      (add_le_add) (le_mul_of_one_le_right hX hL) (mul_le_mul_of_nonneg_left hm hY)
    _ = _ := by dsimp only [C]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingEarlyCost.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingAmplitude_initial_regular_harmonic_cost {J : Type}
    (P Pg I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPg : ∀ p ∈ Pg, p.Prime)
    (b d rinit : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    (q : J → ℕ) [∀ i, Fact (q i).Prime] (g : ∀ i, ZMod (q i) → ℂ)
    (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset J) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (outside : List ℕ)
    (μ : ℕ → P → ℝ) (hμ0 : ∀ j a, 0 ≤ μ j a)
    (childBound pivotBound V : ℕ → ℕ)
    (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (G : ℕ → ℝ)
    (n r : ℕ) (hlen : 4 + r + 4 * n = rinit + rinit)
    (Q : MovingRegularSlot n r (b + b) → Finset ℕ)
    (lower : TreeLeafIndex n × Fin r → ℝ)
    (hlower : ∀ j : TreeLeafIndex n × Fin r, ∀ q : P,
      primeSubsetPrior P (Q (j.1, .inl j.2)) q ≠ 0 → Real.exp (lower j) ≤ (q : ℝ))
    (hvg : ∀ q : Pg, smoothGiantPrior Pg φ (G (n + 1)) q ≠ 0 → V n < (q : ℕ)) (hvr : ∀ i (q : P), primeSubsetPrior P (Q i) q ≠ 0 → V n < (q : ℕ))
    (hsep : ∀ q : Pg, smoothGiantPrior Pg φ (G (n + 1)) q ≠ 0 →
      ∀ i (a : P), primeSubsetPrior P (Q i) a ≠ 0 → (q : ℕ) ≠ (a : ℕ))
    (Gmin : ℝ) (hX : ∀ q : Pg, smoothGiantPrior Pg φ (G (n + 1)) q ≠ 0 → Real.exp Gmin ≤ (q : ℝ))
    (greg ggiant : ∀ q : ℕ, ZMod q → ℂ) (favorable : ℕ → Bool) :
    let Fw := movingOriginalLeaf Subtype.val q
      (initialMovingDataCutoff Subtype.val b d rinit cb cd sl sr fallback) g Dq S ψ X lo hi
    let K := Real.exp (smoothGiantLogNormalizer Pg φ (G (n + 1)) - Gmin -
      ((∑ j, lower j) + (2 ^ n : ℕ) * (2 * cb - 2))) * ((Fintype.card (MovingRegularSlot n r (b + b))).factorial : ℝ) *
        (∏ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹)
    movingAmplitudeDiagonal Subtype.val outside μ childBound pivotBound V Fw φ G n r (b + b) Pg I
      (smoothGiantPrior Pg φ (G (n + 1))) (fun i => primeSubsetPrior P (Q i)) greg ggiant favorable ≤
      K * movingAmplitudeRegularEnergy P Pg I outside μ childBound pivotBound V Fw φ G n r (b + b) Q greg := by
  intro Fw K
  have hFw x : Fw x 0 = 0 := movingOriginalLeaf_zero Subtype.val q
    (initialMovingDataCutoff Subtype.val b d rinit cb cd sl sr fallback)
    (fun _ => initialMovingDataCutoff_zero Subtype.val b d rinit cb cd sl sr fallback _)
    g Dq S ψ X lo hi x
  have hdiag := movingAmplitude_harmonic_diagonal_live P Pg I hP hPg outside μ hμ0
    childBound pivotBound V Fw hFw φ hφ0 hφ1 G n r (b + b) Q hvg hvr hsep greg ggiant favorable
  apply hdiag.trans
  dsimp only at hdiag ⊢
  unfold movingAmplitudeRegularEnergy
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  by_cases hu : (∏ i, μ n (u i)) = 0
  · simp only [hu, zero_mul, mul_zero, Finset.sum_const_zero, le_refl]
  have hU : 0 ≤ (∏ i, μ n (u i)) * (∏ i, (u i : ℕ) : ℕ) :=
    mul_nonneg (Finset.prod_nonneg (fun i _ => hμ0 n (u i))) (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro p hp
  apply Finset.sum_le_sum
  intro a _
  let α := movingAmplitudePrior Pg n r (b + b) V (smoothGiantPrior Pg φ (G (n + 1)))
    (fun i => primeSubsetPrior P (Q i)) a
  have hα : 0 ≤ α := mul_nonneg (smoothGiantPrior_nonneg Pg φ (G (n + 1)) hφ0 a.1)
    (Finset.prod_nonneg (fun i _ => primeSubsetPrior_nonneg P (Q i) (a.2.1 i)))
  by_cases ha : α = 0
  · simp only [show movingAmplitudePrior Pg n r (b + b) V (smoothGiantPrior Pg φ (G (n + 1)))
      (fun i => primeSubsetPrior P (Q i)) a = 0 from ha, zero_mul, mul_zero, le_refl]
  have hν i : primeSubsetPrior P (Q i) (a.2.1 i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha) i (Finset.mem_univ i)
  by_cases hc : movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V Fw φ G
      n (4 + r) (b + b) a.2.2.val (movingRestoreSample n r (b + b) u a.2.1) p a.1 = 0
  · simp only [hc, zero_mul, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, le_refl]
  have hprod := movingTemplateCoefficient_original_initial_full_lower Subtype.val
    (fun p => (hP _ p.property).pos) b d rinit cb cd sl sr fallback q g Dq S ψ X lo hi
    outside μ childBound pivotBound V φ G n r a.2.2.val u a.2.1 hlen lower
    (fun j => hlower j _ (hν _)) p a.1 hc
  have hcost := moving_harmonic_full_counterpart_le n r (b + b) Q
    (smoothGiantLogNormalizer Pg φ (G (n + 1))) Gmin
    ((∑ j, lower j) + (2 ^ n : ℕ) * (2 * cb - 2)) a.1
    (fun i => (a.2.1 i : ℕ)) (hX a.1 (left_ne_zero_of_mul ha)) hprod
  have hpos := mul_nonneg hU (hφ0 (Real.log p - G (n + 1)))
  have hcost' := mul_le_mul_of_nonneg_left hcost
    (mul_nonneg (mul_nonneg hpos hα) (sq_nonneg
      ‖movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V Fw φ G
        n (4 + r) (b + b) a.2.2.val (movingRestoreSample n r (b + b) u a.2.1) p a.1 *
        primeProductTransform greg (p * (∏ i, (u i : ℕ)) * outside.prod * (a.1 : ℕ))
          (∏ i, (a.2.1 i : ℕ)) a.2.2.val‖))
  dsimp only [α] at hcost'
  simp only [Nat.cast_prod] at hcost'
  dsimp only [K]
  simp only [Nat.cast_prod]
  convert hcost' using 1 <;> ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingEarlyEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingAmplitudeRegularEnergy_initial_le {J : Type}
    (P Pg I : Finset ℕ) (b d rinit : ℕ) (cb cd : ℝ)
    (sl sr : Fin d → P) (fallback : P)
    (q : J → ℕ) [∀ i, Fact (q i).Prime] (g : ∀ i, ZMod (q i) → ℂ)
    (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset J) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (hμ0 : ∀ j a, 0 ≤ μ j a)
    (childBound pivotBound V : ℕ → ℕ)
    (φ : ℝ → ℝ) (hφ : ∀ x, 0 ≤ φ x) (G : ℕ → ℝ)
    (n r : ℕ) (hlen : 4 + r + 4 * n = rinit + rinit)
    (Q : MovingRegularSlot n r (b + b) → Finset ℕ)
    (greg : ∀ q : ℕ, ZMod q → ℂ) :
    movingAmplitudeRegularEnergy P Pg I outside μ childBound pivotBound V
      (movingOriginalLeaf Subtype.val q
        (initialMovingDataCutoff Subtype.val b d rinit cb cd sl sr fallback) g Dq S ψ X lo hi)
      φ G n r (b + b) Q greg ≤
    movingAmplitudeRegularEnergy P Pg I outside μ childBound pivotBound V
      (movingOriginalLeaf Subtype.val q (fun _ => movingCompactLeaf (V 0)) g Dq S ψ X lo hi)
      φ G n r (b + b) Q greg := by
  unfold movingAmplitudeRegularEnergy
  dsimp only
  apply Finset.sum_le_sum
  intro u _
  by_cases hu : (∏ i, μ n (u i)) = 0
  · simp only [hu, zero_mul, le_refl]
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (Finset.prod_nonneg (fun i _ => hμ0 n (u i))) (Nat.cast_nonneg _))
  apply Finset.sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ (hφ _)
  apply Finset.sum_le_sum
  intro a _
  let α := movingAmplitudePrior Pg n r (b + b) V (smoothGiantPrior Pg φ (G (n + 1)))
    (fun i => primeSubsetPrior P (Q i)) a
  have hα : 0 ≤ α := mul_nonneg (smoothGiantPrior_nonneg Pg φ (G (n + 1)) hφ a.1)
    (Finset.prod_nonneg (fun i _ => primeSubsetPrior_nonneg P (Q i) (a.2.1 i)))
  apply mul_le_mul_of_nonneg_left _ hα
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [norm_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have he := movingTemplateCoefficient_original_initial_norm_le Subtype.val b d rinit cb cd
    sl sr fallback q g Dq S ψ X lo hi outside μ childBound pivotBound V φ G n (4 + r)
    a.2.2.val (movingRestoreSample n r (b + b) u a.2.1) hlen p a.1
  rw [movingTemplateCoefficient_original_leaf_congr Subtype.val q outside μ
    childBound pivotBound V (fun s => if s = 0 then 0 else 1) (movingCompactLeaf (V 0))
    (fun s hs => by simp only [movingCompactLeaf, hs, ite_true]) g Dq S ψ X lo hi φ G
    n (4 + r) (b + b) a.2.2.val ((mem_transferFrequencyRange _ _).mp a.2.2.property)] at he
  exact he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingHarmonicCost.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingAmplitude_initial_full_harmonic_cost {J : Type}
    (P Pg I : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPg : ∀ p ∈ Pg, p.Prime)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    (q : J → ℕ) [∀ i, Fact (q i).Prime] (g : ∀ i, ZMod (q i) → ℂ)
    (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset J) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (hμ0 : ∀ j a, 0 ≤ μ j a)
    (childBound pivotBound V : ℕ → ℕ)
    (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (G : ℕ → ℝ)
    (n a : ℕ) (hlen : 4 + a + 4 * n = r + r)
    (Q : MovingRegularSlot n a (b + b) → Finset ℕ)
    (hidentical : ∀ j k : TreeLeafIndex n × Fin (b + b),
      primeSubsetPrior P (Q (movingTemplateBulk n a (b + b) j)) =
        primeSubsetPrior P (Q (movingTemplateBulk n a (b + b) k)))
    (hvg : ∀ p : Pg, smoothGiantPrior Pg φ (G (n + 1)) p ≠ 0 → V n < (p : ℕ))
    (hvr : ∀ i (p : P), primeSubsetPrior P (Q i) p ≠ 0 → V n < (p : ℕ))
    (hsep : ∀ p : Pg, smoothGiantPrior Pg φ (G (n + 1)) p ≠ 0 →
      ∀ i (z : P), primeSubsetPrior P (Q i) z ≠ 0 → (p : ℕ) ≠ (z : ℕ))
    (Gmin : ℝ) (hX : ∀ p : Pg, smoothGiantPrior Pg φ (G (n + 1)) p ≠ 0 →
      Real.exp Gmin ≤ (p : ℝ))
    (lower : TreeLeafIndex n × Fin a → ℝ)
    (hlower : ∀ j : TreeLeafIndex n × Fin a, ∀ p : P,
      primeSubsetPrior P (Q (j.1, .inl j.2)) p ≠ 0 → Real.exp (lower j) ≤ (p : ℝ))
    (greg ggiant : ∀ p : ℕ, ZMod p → ℂ) (favorable : ℕ → Bool) :
    let F := movingOriginalLeaf Subtype.val q
      (initialMovingDataCutoff Subtype.val b d r cb cd sl sr fallback) g Dq S ψ X lo hi
    let K := Real.exp (smoothGiantLogNormalizer Pg φ (G (n + 1)) - Gmin -
      ((∑ j, lower j) + (2 ^ n : ℕ) * (2 * cb - 2))) *
      ((Fintype.card (MovingRegularSlot n a (b + b))).factorial : ℝ) *
      (∏ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹)
    movingAmplitudeDiagonal Subtype.val outside μ childBound pivotBound V F φ G n a (b + b)
      Pg I (smoothGiantPrior Pg φ (G (n + 1))) (fun i => primeSubsetPrior P (Q i))
      greg ggiant favorable ≤
    K * movingAmplitudeSymmetrizedRegularEnergy P Pg I outside μ childBound pivotBound V F φ G
      n a (b + b) Q greg := by
  intro F K
  have hF (x) : F x 0 = 0 := movingOriginalLeaf_zero Subtype.val q
    (initialMovingDataCutoff Subtype.val b d r cb cd sl sr fallback)
    (fun _ => initialMovingDataCutoff_zero Subtype.val b d r cb cd sl sr fallback _)
    g Dq S ψ X lo hi x
  apply movingAmplitude_symmetrized_full_harmonic_cost_live P Pg I hP hPg outside μ hμ0
    childBound pivotBound V F hF φ hφ0 hφ1 G n a (b + b) Q hidentical hvg hvr hsep Gmin hX
    ((∑ j, lower j) + (2 ^ n : ℕ) * (2 * cb - 2)) _ greg ggiant favorable
  intro u _ z hz p hp
  exact movingSymmetrizedTemplateCoefficient_original_initial_full_lower Subtype.val
    (fun p => (hP _ p.property).pos) b d r cb cd sl sr fallback q g Dq S ψ X lo hi
    outside μ childBound pivotBound V φ G n a z.2.2.val u z.2.1 hlen lower
    (fun j => hlower j _ (hz _)) p z.1 hp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledIntegerRigidity.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def scheduledPivotBound (G : ℝ) (cs : List ℕ) (n : ℕ) : ℕ :=
  ⌈Real.exp (G + 1 + (2 : ℝ) ^ n * 4 * (((cs.drop n).headD 0 : ℝ) + 1))⌉₊

noncomputable def scheduledProductRounding (width : ℝ) (cs : List ℕ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * (width + 14 + 4 * cs.length)

theorem scheduledPivotBound_upper (G width : ℝ) (cs : List ℕ) (n : ℕ)
    (hG : 1 ≤ G) (hwidth : 0 ≤ width) :
    (scheduledPivotBound G cs n : ℝ) ≤
      Real.exp (movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs) n +
        scheduledProductRounding width cs n) := by
  let T := movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs) n
  let Z := G + 1 + (2 : ℝ) ^ n * 4 * (((cs.drop n).headD 0 : ℝ) + 1)
  have hr : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hZ : 0 ≤ Z := by
    dsimp only [Z]
    positivity
  have hceil : (scheduledPivotBound G cs n : ℝ) ≤ 2 * Real.exp Z := by
    have hh := (Nat.ceil_lt_add_one (Real.exp_nonneg Z)).le
    have hz := Real.one_le_exp hZ
    change (⌈Real.exp Z⌉₊ : ℝ) ≤ _
    linarith
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmargin : Real.log 2 + Z ≤ T + scheduledProductRounding width cs n := by
    dsimp only [T, Z, scheduledProductRounding]
    rw [selected_cell_pivot_exponent]
    have hw := mul_nonneg (show 0 ≤ (2 : ℝ) ^ n by positivity) hwidth
    have hl := mul_nonneg (show 0 ≤ (2 : ℝ) ^ n by positivity)
      (Nat.cast_nonneg cs.length (α := ℝ))
    nlinarith only [hlog, hr, hw, hl]
  apply hceil.trans
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
  exact Real.exp_le_exp.mpr hmargin

theorem scheduled_retained_product_exponent (G Y cb cd width Dlog : ℝ)
    (top : ℕ) (cs : List ℕ) (n : ℕ) :
    movingProductExponent (movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs))
        (Y + selectedInitialLogCenter G Y cb cd top cs + width - Dlog) n -
      movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs) n -
      (G - 1 + (∑ i, scheduledSmallLower top (cs.drop (n + 1)) n i) +
        (2 : ℝ) ^ n * (2 * cb - 2)) =
      (2 : ℝ) ^ n * (2 * cd - Dlog + width + 10 + 4 * (cs.drop (n + 1)).length) := by
  rw [selectedProductExponent_eq, selected_cell_pivot_exponent, nat_cell_drop_sum cs n,
    scheduledSmallLower_sum]
  have hs := list_sum_sub_one ((cs.drop (n + 1)).map (fun j : ℕ => (j : ℝ)))
  simp only [List.map_map, Function.comp_def, List.length_map] at hs
  rw [hs]
  push_cast
  ring

theorem scheduled_retained_product_rounding (G Y cb cd width Dlog : ℝ)
    (top : ℕ) (cs : List ℕ) (n : ℕ) (hD : 2 * cd - 2 ≤ Dlog) :
    movingProductExponent (movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs))
        (Y + selectedInitialLogCenter G Y cb cd top cs + width - Dlog) n -
      movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs) n -
      scheduledProductRounding width cs n ≤
      G - 1 + (∑ i, scheduledSmallLower top (cs.drop (n + 1)) n i) +
        (2 : ℝ) ^ n * (2 * cb - 2) := by
  have he := scheduled_retained_product_exponent G Y cb cd width Dlog top cs n
  have hlen : ((cs.drop (n + 1)).length : ℝ) ≤ cs.length := by
    exact_mod_cast (show (cs.drop (n + 1)).length ≤ cs.length by simp only [List.length_drop]; omega)
  have hr : 0 ≤ (2 : ℝ) ^ n := by positivity
  have hh := mul_le_mul_of_nonneg_left (show
    2 * cd - Dlog + width + 10 + 4 * (cs.drop (n + 1)).length ≤ width + 14 + 4 * cs.length by
      linarith only [hD, hlen]) hr
  unfold scheduledProductRounding
  linarith only [he, hh]

theorem scheduled_original_retained_product_lower {A I : Type} [Fintype A]
    (value : A → ℕ) (hvalue : ∀ x, 0 < value x)
    (b d top : ℕ) (cs : List ℕ) (cb cd G Y width Dlog : ℝ)
    (sl sr : Fin d → A) (fallback : A)
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (g : ∀ i, ZMod (q i) → ℂ)
    (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (outside : List ℕ) (μ : ℕ → A → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (φ : ℝ → ℝ) (n : ℕ) (hn : n < cs.length)
    (u : TreeLeafIndex n × Fin 4 → A)
    (right : MovingRegularSlot n (scheduledSmallLength (cs.drop (n + 1))) (b + b) → A)
    (p XR : ℕ) (w : ℤ) (hXR : Real.exp (G - 1) ≤ (XR : ℝ))
    (hD : 2 * cd - 2 ≤ Dlog)
    (hlower : ∀ j, Real.exp (scheduledSmallLower top (cs.drop (n + 1)) n j) ≤
      (value (right (j.1, .inl j.2)) : ℝ))
    (hcoeff : movingTemplateCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q
        (initialMovingDataCutoff value b d (initialSmallCellList top cs).length cb cd sl sr fallback)
        g Dq S ψ X lo hi) φ (fun _ => G) n
      (4 + scheduledSmallLength (cs.drop (n + 1))) (b + b) w
      (movingRestoreSample n (scheduledSmallLength (cs.drop (n + 1))) (b + b) u right) p XR ≠ 0) :
    let T := movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs)
    let W := Y + selectedInitialLogCenter G Y cb cd top cs + width - Dlog
    Real.exp (movingProductExponent T W n - T n - scheduledProductRounding width cs n) ≤
      ((XR * ∏ i, value (right i) : ℕ) : ℝ) := by
  intro T W
  have hprod := movingTemplateCoefficient_original_initial_full_lower value hvalue b d
    (initialSmallCellList top cs).length cb cd sl sr fallback q g Dq S ψ X lo hi outside μ
    childBound pivotBound V φ (fun _ => G) n (scheduledSmallLength (cs.drop (n + 1))) w
    u right (scheduled_drop_length_balance top cs n hn) _ hlower p XR hcoeff
  have hround := scheduled_retained_product_rounding G Y cb cd width Dlog top cs n hD
  apply (Real.exp_le_exp.mpr hround).trans
  rw [Real.exp_add, Real.exp_add, Nat.cast_mul]
  push_cast at hprod
  simpa only [Real.exp_add, Nat.cast_prod, mul_assoc] using
    mul_le_mul hXR hprod (Real.exp_nonneg _) (Nat.cast_nonneg XR)

theorem scheduled_integer_rigidity (G Y cb cd width Dlog m : ℝ)
    (top : ℕ) (cs : List ℕ) (n R : ℕ)
    (hG : 1 ≤ G) (hwidth : 0 ≤ width)
    (hbudget : 40 * (width + 14 + 4 * cs.length) + 20 * Real.log 2 < m)
    (hR : Real.exp (
      movingProductExponent (movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs))
        (Y + selectedInitialLogCenter G Y cb cd top cs + width - Dlog) n -
      movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs) n -
      scheduledProductRounding width cs n) ≤ (R : ℝ))
    (hmargin : (1 / 20 : ℝ) * (2 : ℝ) ^ n * m ≤
      (movingProductExponent (movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs))
          (Y + selectedInitialLogCenter G Y cb cd top cs + width - Dlog) n -
        2 * movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs) n) -
      movingProductFrequencyExponent
        (movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs))
        (Y + selectedInitialLogCenter G Y cb cd top cs + width - Dlog) (Y - Dlog) (m / 4) n) :
    2 * scheduledPivotBound G cs n *
      movingProductNaturalCutoff
        (movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs))
        (Y + selectedInitialLogCenter G Y cb cd top cs + width - Dlog) (Y - Dlog) (m / 4) n < R := by
  apply movingProductNaturalCutoff_rigidity _ _ _ _ (scheduledProductRounding width cs n)
    n (scheduledPivotBound G cs n) R (scheduledPivotBound_upper G width cs n hG hwidth) hR
  have hr : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hr0 : 0 < (2 : ℝ) ^ n := by positivity
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hh := mul_lt_mul_of_pos_left hbudget hr0
  have hl := mul_le_mul_of_nonneg_right hr hlog
  unfold scheduledProductRounding
  nlinarith only [hh, hl, hmargin]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledCompensationBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem selected_scheduled_pivot_bound
    {A B : Set ℕ} {N hi top : ℕ} {a C L X G : ℝ} {D P : Finset ℕ}
    {cs : List ℕ} {targets : List ℝ}
    (hcs : List.Forall₂ (fun j t => SelectedSmallTailCell A B N a C L X hi D (t / 4) j)
      cs targets) (n : ℕ) (hn : n < cs.length)
    (u : TreeLeafIndex n × Fin 4 → P)
    (hu : (∏ i, completedCompensationPrior A B N X hi D P top cs n (u i)) ≠ 0)
    (p : ℕ) (hp : p ∈ Finset.Ioc ⌊Real.exp (G - 1)⌋₊ ⌊Real.exp (G + 1)⌋₊) :
    p * (∏ i, (u i : ℕ)) ≤ scheduledPivotBound G cs n := by
  have hc := forall₂_headD_drop hcs n hn
  have hprime (i : TreeLeafIndex n × Fin 4) :
      (u i : ℝ) ≤ Real.exp (((cs.drop n).headD 0 : ℝ) + 1) := by
    have hnz := Finset.prod_ne_zero_iff.mp hu i (Finset.mem_univ i)
    rw [completedCompensationPrior_used A B N X hi D P top cs n hn] at hnz
    have hmem := primeSubsetPrior_support P _ (u i) hnz
    exact (hc.2.2.2.2.2.2 _ hmem).2.2.1
  have hprod := Finset.prod_le_prod₀ (fun i (_ : i ∈ Finset.univ) => by positivity :
      ∀ i ∈ Finset.univ, 0 ≤ (u i : ℝ)) (fun i _ => hprime i)
  have hprod' : ((∏ i, (u i : ℕ) : ℕ) : ℝ) ≤
      Real.exp ((2 : ℝ) ^ n * 4 * (((cs.drop n).headD 0 : ℝ) + 1)) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, card_treeLeafIndex,
      Fintype.card_fin, ← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_prod] using hprod
  have hpFloor : (p : ℝ) ≤ (⌊Real.exp (G + 1)⌋₊ : ℝ) := by
    exact_mod_cast (Finset.mem_Ioc.mp hp).2
  have hp' : (p : ℝ) ≤ Real.exp (G + 1) :=
    hpFloor.trans (Nat.floor_le (Real.exp_nonneg _))
  have htotal := mul_le_mul hp' hprod' (by positivity) (Real.exp_nonneg _)
  rw [← Real.exp_add, ← Nat.cast_mul] at htotal
  have hfinal : ((p * ∏ i, (u i : ℕ) : ℕ) : ℝ) ≤
      (scheduledPivotBound G cs n : ℝ) := htotal.trans (Nat.le_ceil _)
  exact_mod_cast hfinal

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledPrimeRanges.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

theorem scheduledSmallCell_property (P : ℕ → Prop) (top : ℕ) (cs : List ℕ)
    (htop : P top) (hcs : ∀ c ∈ cs, P c) :
    ∀ i, P (scheduledSmallCell top cs i) := by
  induction cs with
  | nil => exact fun _ => htop
  | cons c cs ih =>
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [scheduledSmallCell, Fin.append_left] using hcs c (by simp)
    · simpa only [scheduledSmallCell, Fin.append_right] using
        ih (fun d hd => hcs d (by simp [hd])) j

theorem mem_initialSmallCellList_of_eq_or_mem (top : ℕ) (cs : List ℕ) (j : ℕ)
    (h : j = top ∨ j ∈ cs) : j ∈ initialSmallCellList top cs := by
  rcases h with rfl | hj
  · simp [initialSmallCellList]
  · simp only [initialSmallCellList, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨j, hj, by simp⟩

theorem completedCompensationCell_mem_initial (top : ℕ) (cs : List ℕ) (n : ℕ) :
    completedCompensationCell top cs n ∈ initialSmallCellList top cs := by
  apply mem_initialSmallCellList_of_eq_or_mem
  by_cases hn : n < cs.length
  · right
    rw [completedCompensationCell_used top cs n hn, list_headD_drop_get cs 0 n hn]
    exact List.get_mem _ _
  · left
    simp only [completedCompensationCell, List.drop_eq_nil_of_le (Nat.le_of_not_gt hn),
      List.headD_nil]

theorem scheduledSmallCell_mem_initial (top : ℕ) (cs : List ℕ) (j : ℕ)
    (i : Fin (scheduledSmallLength (cs.drop j))) :
    scheduledSmallCell top (cs.drop j) i ∈ initialSmallCellList top cs := by
  apply scheduledSmallCell_property
  · exact mem_initialSmallCellList_of_eq_or_mem top cs top (Or.inl rfl)
  · intro c hc
    exact mem_initialSmallCellList_of_eq_or_mem top cs c
      (Or.inr (List.mem_of_mem_drop hc))

theorem selected_cell_prime_range
    {A B : Set ℕ} {N hi j : ℕ} {a C L X target : ℝ} {D : Finset ℕ}
    (h : SelectedSmallTailCell A B N a C L X hi D target j)
    (hindex : Real.exp ((1 / 100 : ℝ) * L) ≤ (j : ℝ))
    (p : ℕ) (hp : p ∈ selectedTailCellPrimes A B N X hi D j) :
    p ∈ initialRegularPrimeRange L ∧
      Real.exp (Real.exp ((1 / 100 : ℝ) * L)) ≤ (p : ℝ) := by
  refine ⟨h.subset_initialRegularPrimeRange hp, ?_⟩
  exact (Real.exp_le_exp.mpr hindex).trans (h.2.2.2.2.2.2 p hp).2.1.le

theorem completedCompensationSets_range
    {A B : Set ℕ} {N hi top : ℕ} {a C L X target : ℝ} {D : Finset ℕ}
    {cs : List ℕ} {targets : List ℝ}
    (htop : SelectedSmallTailCell A B N a C L X hi D target top)
    (hcs : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L X hi D (w / 4) j) cs targets)
    (hlower : ∀ j ∈ initialSmallCellList top cs, Real.exp ((1 / 100 : ℝ) * L) ≤ (j : ℝ))
    (n p : ℕ) (hp : p ∈ completedCompensationSets A B N X hi D top cs n) :
    p ∈ initialRegularPrimeRange L ∧
      Real.exp (Real.exp ((1 / 100 : ℝ) * L)) ≤ (p : ℝ) := by
  obtain ⟨t, ht⟩ := completedCompensationCell_selected htop hcs n
  exact selected_cell_prime_range ht
    (hlower _ (completedCompensationCell_mem_initial top cs n)) p hp

theorem scheduledRegularPrimeSets_range
    {A B : Set ℕ} {N hi top : ℕ} {a C L X target : ℝ} {D Qb : Finset ℕ}
    {cs : List ℕ} {targets : List ℝ}
    (htop : SelectedSmallTailCell A B N a C L X hi D target top)
    (hcs : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L X hi D (w / 4) j) cs targets)
    (hL : 0 ≤ L)
    (hlower : ∀ j ∈ initialSmallCellList top cs, Real.exp ((1 / 100 : ℝ) * L) ≤ (j : ℝ))
    (hbulk : Qb ⊆ initialRegularPrimeRange L)
    (hbulklower : ∀ p ∈ Qb, Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ≤ (p : ℝ))
    (n m j : ℕ) (i : MovingRegularSlot n (scheduledSmallLength (cs.drop j)) m)
    (p : ℕ) (hp : p ∈ scheduledRegularPrimeSets
      (selectedTailCellPrimes A B N X hi D) Qb top (cs.drop j) n m i) :
    p ∈ initialRegularPrimeRange L ∧
      Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ≤ (p : ℝ) := by
  rcases i with ⟨u, i | i⟩
  · have hm := scheduledSmallCell_mem_initial top cs j i
    obtain ⟨t, ht⟩ := initial_selected_cells_valid htop hcs _ hm
    obtain ⟨hmem, hlow⟩ := selected_cell_prime_range ht (hlower _ hm) p hp
    refine ⟨hmem, (le_trans ?_ hlow)⟩
    apply Real.exp_le_exp.mpr
    apply Real.exp_le_exp.mpr
    nlinarith only [hL]
  · exact ⟨hbulk hp, hbulklower p hp⟩

theorem scheduledSmallLower_prime_bound (A B : Set ℕ) (N hi top : ℕ)
    (X : ℝ) (D Qb : Finset ℕ) (cs : List ℕ) (n m : ℕ)
    (i : TreeLeafIndex n × Fin (scheduledSmallLength cs)) (p : ℕ)
    (hp : p ∈ scheduledRegularPrimeSets
      (selectedTailCellPrimes A B N X hi D) Qb top cs n m (i.1, .inl i.2)) :
    Real.exp (scheduledSmallLower top cs n i) ≤ (p : ℝ) := by
  have hmem := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
  obtain ⟨hprime, _, hlo, _⟩ := mem_primeLogCellSet_iff.mp hmem
  apply (Real.le_log_iff_exp_le (by exact_mod_cast hprime.pos)).mp
  dsimp only [scheduledSmallLower]
  linarith

theorem scheduledRegularPrimeSets_sub_mass
    {A B : Set ℕ} {N hi top : ℕ} {a C L X target : ℝ} {D Qb : Finset ℕ}
    {cs : List ℕ} {targets : List ℝ}
    (htop : SelectedSmallTailCell A B N a C L X hi D target top)
    (hcs : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L X hi D (w / 4) j) cs targets)
    (P : Finset ℕ) (hP : initialRegularPrimeRange L ⊆ P) (hbulk : Qb ⊆ P)
    (hmass : Real.exp (-(2 * L)) ≤ ∑ p ∈ Qb, (p : ℝ)⁻¹)
    (n m j : ℕ) (i : MovingRegularSlot n (scheduledSmallLength (cs.drop j)) m) :
    let Q := scheduledRegularPrimeSets (selectedTailCellPrimes A B N X hi D)
      Qb top (cs.drop j) n m i
    Q ⊆ P ∧ Real.exp (-(2 * L)) ≤ ∑ p ∈ Q, (p : ℝ)⁻¹ := by
  intro Q
  rcases i with ⟨u, i | i⟩
  · have hm := scheduledSmallCell_mem_initial top cs j i
    obtain ⟨t, ht⟩ := initial_selected_cells_valid htop hcs _ hm
    exact ⟨ht.subset_initialRegularPrimeRange.trans hP, ht.2.2.2.1⟩
  · exact ⟨hbulk, hmass⟩

theorem scheduledRegularPrior_normalized
    {A B : Set ℕ} {N hi top : ℕ} {a C L X target : ℝ} {D Qb : Finset ℕ}
    {cs : List ℕ} {targets : List ℝ}
    (htop : SelectedSmallTailCell A B N a C L X hi D target top)
    (hcs : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L X hi D (w / 4) j) cs targets)
    (P : Finset ℕ) (hP : initialRegularPrimeRange L ⊆ P) (hbulk : Qb ⊆ P)
    (hmass : Real.exp (-(2 * L)) ≤ ∑ p ∈ Qb, (p : ℝ)⁻¹)
    (n m j : ℕ) (i : MovingRegularSlot n (scheduledSmallLength (cs.drop j)) m) :
    let ν := scheduledRegularPrior
      (fun c => primeSubsetPrior P (selectedTailCellPrimes A B N X hi D c))
      (primeSubsetPrior P Qb) top (cs.drop j) n m
    (∑ p : P, ν i p) = 1 ∧
      (∀ p : P, 0 ≤ ν i p ∧ (p : ℝ) * ν i p ≤ Real.exp (2 * L)) := by
  intro ν
  have hd := scheduledRegularPrimeSets_sub_mass htop hcs P hP hbulk hmass n m j i
  let Q := scheduledRegularPrimeSets (selectedTailCellPrimes A B N X hi D)
    Qb top (cs.drop j) n m i
  have he : ν i = primeSubsetPrior P Q :=
    congrFun (scheduledRegularPrior_prime (selectedTailCellPrimes A B N X hi D)
      Qb P top (cs.drop j) n m) i
  rw [he]
  refine ⟨primeSubsetPrior_mass P Q hd.1 ((Real.exp_pos _).trans_le hd.2).ne', ?_⟩
  intro p
  refine ⟨primeSubsetPrior_nonneg P Q p, (prime_mul_primeSubsetPrior_le P Q p).trans ?_⟩
  have h := inv_anti₀ (Real.exp_pos _) hd.2
  simpa only [Real.exp_neg, inv_inv] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledCoefficientGap.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem selected_scheduled_coefficient_gap
    {A B : Set ℕ} {N hi top : ℕ} {a C L Y G cb cd Dlog Bs BD Bz : ℝ}
    {D P Qb : Finset ℕ} {cs : List ℕ} (k n : ℕ) (hn : n < k)
    (hk : 1 ≤ k) (hm : 64 ≤ (spectatorBulkCount k L : ℝ))
    (hP : ∀ p ∈ P, p.Prime) (hG : 1 ≤ G) (hD : |Dlog - 2 * cd| ≤ 2)
    (herror : 256 * tailDefectBudget a C Y + 9 ≤ (spectatorBulkCount k L : ℝ) / 40)
    (hBD : Bs + 1 ≤ BD) (hBz : 8 ≤ Bz)
    (hbudget : 40 * (2 * ((initialSmallCellList top cs).length + 3) + 14 + 4 * cs.length) +
      20 * Real.log 2 < (spectatorBulkCount k L : ℝ))
    (hcs : List.Forall₂
      (fun j t => SelectedSmallTailCell A B N a C L Y hi D (t / 4) j)
      cs (movingCompensationTargets
        (movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L))
        (movingCompensationGaps k BD Bz L)))
    (b d : ℕ) (sl sr : Fin d → P) (fallback : P)
    {I : Type} (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo upper : ℝ) (φ : ℝ → ℝ)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (childBound pivotBound : ℕ → ℕ)
    (u : TreeLeafIndex n × Fin 4 → P)
    (right : MovingRegularSlot n (scheduledSmallLength (cs.drop (n + 1))) (b + b) → P)
    (hright : ∀ i, (right i : ℕ) ∈ scheduledRegularPrimeSets
      (selectedTailCellPrimes A B N Y hi D) Qb top (cs.drop (n + 1)) n (b + b) i)
    (p XR : ℕ) (w : ℤ) (hXR : Real.exp (G - 1) ≤ (XR : ℝ)) :
    let width : ℝ := 2 * ((initialSmallCellList top cs).length + 3)
    let T := movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs)
    let W := Y + selectedInitialLogCenter G Y cb cd top cs + width - Dlog
    let V := movingProductNaturalCutoff T W (Y - Dlog) ((spectatorBulkCount k L : ℝ) / 4)
    pivotBound (n + 1) = scheduledPivotBound G cs n →
    childBound (n + 1) = V n →
    movingTemplateCoefficient Subtype.val outside μ childBound pivotBound V
      (movingOriginalLeaf Subtype.val q
        (initialMovingDataCutoff Subtype.val b d (initialSmallCellList top cs).length cb cd sl sr fallback)
        g Dq S ψ X lo upper) φ (fun _ => G) n
      (4 + scheduledSmallLength (cs.drop (n + 1))) (b + b) w
      (movingRestoreSample n (scheduledSmallLength (cs.drop (n + 1))) (b + b) u right) p XR ≠ 0 →
    2 * pivotBound (n + 1) * childBound (n + 1) < XR * (∏ i, (right i : ℕ)) := by
  intro width T W V hpivot hchild hcoeff
  have hlen : cs.length = k := by
    simpa only [movingCompensationTargets_length, movingCompensationGaps_length] using hcs.length_eq
  have hDl : 2 * cd - 2 ≤ Dlog := by linarith only [(abs_le.mp hD).1]
  have hDu : Dlog ≤ 2 * cd + 2 := by linarith only [(abs_le.mp hD).2]
  have hr := scheduled_original_retained_product_lower Subtype.val
    (fun x => (hP _ x.property).pos) b d top cs cb cd G Y width Dlog sl sr fallback
    q g Dq S ψ X lo upper outside μ childBound pivotBound V φ n (by omega) u right p XR w hXR hDl
    (fun j => scheduledSmallLower_prime_bound A B N hi top Y D Qb (cs.drop (n + 1)) n
      (b + b) j _ (hright _)) hcoeff
  have hg := selected_scheduled_rigidity_margin (top := top) (cb := cb) (width := width)
    k n hn hk hm hDu herror hBD hBz hcs
  have hgap := scheduled_integer_rigidity G Y cb cd width Dlog (spectatorBulkCount k L)
    top cs n (XR * ∏ i, (right i : ℕ)) hG (by dsimp only [width]; positivity) hbudget hr hg
  rwa [hpivot, hchild]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledIterationThresholds.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

theorem eventual_scheduled_iteration_thresholds (k : ℕ) (hk : 2 ≤ k) (a C : ℝ)
    (hklarge : 20480 * tailCellLinearRate a C + 720 ≤ (k : ℝ) ^ 4) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, 0 < Y → Y ≤ Real.exp L →
      ∀ (top : ℕ) (cs : List ℕ), cs.length = k →
      256 ≤ (spectatorBulkCount k L : ℝ) ∧
      (8 + 4 * cs.length : ℕ) ≤ L ∧
      256 * tailDefectBudget a C Y + 9 ≤ (spectatorBulkCount k L : ℝ) / 40 ∧
      40 * (2 * ((initialSmallCellList top cs).length + 3) + 14 + 4 * cs.length) +
        20 * Real.log 2 < (spectatorBulkCount k L : ℝ) := by
  have hkt : 0 < k := by omega
  have hm := spectatorBulkCount_tendsto k hkt
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((8 + 4 * k : ℕ) : ℝ),
    hm.eventually (eventually_ge_atTop (256 : ℝ)),
    hm.eventually (eventually_gt_atTop (40 * (2 * ((3 + 2 * k : ℕ) + 3) + 14 + 4 * k) +
      20 * Real.log 2))] with L hL hcount hmass hround
  intro Y hY hYupper top cs hlen
  have hR := tailCellLinearRate_nonneg a C
  have hscale : 4 ≤ (k : ℝ) ^ 4 * L := by
    have hk4 : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (show (2 : ℝ) ≤ k by exact_mod_cast hk) 4
      norm_num at hh
      exact hh
    nlinarith only [hk4, hL]
  have hhalf := spectatorBulkCount_half k L hscale
  have hdef := tailDefectBudget_linear a C L Y hL hY hYupper
  have hlinear := mul_le_mul_of_nonneg_right hklarge (show 0 ≤ L by linarith)
  refine ⟨hmass, ?_, ?_, ?_⟩
  · simpa only [hlen] using hcount
  · nlinarith only [hlinear, hhalf, hdef, hL]
  · simpa only [initialSmallCellList_length, hlen] using hround

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledAmplitude.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def scheduledCellAmplitude {A : Type} [Fintype A]
    (value : A → ℕ) (outside : List ℕ) (μ : ℕ → A → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState A → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (Pg : Finset ℕ) (ρ : Pg → ℝ)
    (cell : ℕ → A → ℝ) (bulk : A → ℝ) (top : ℕ) (cs : List ℕ) (n m : ℕ)
    (greg ggiant : ∀ p : ℕ, ZMod p → ℂ) (favorable : ℕ → Bool) : ℂ :=
  movingTemplatePrimeAmplitude value outside μ childBound pivotBound V F φ G
    n (scheduledSmallLength (cs.drop n)) m Pg ρ
    (scheduledRegularPrior cell bulk top (cs.drop n) n m) greg ggiant favorable

theorem scheduledCellAmplitude_restore {A : Type} [Fintype A]
    (value : A → ℕ) (outside : List ℕ) (μ : ℕ → A → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState A → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (Pg : Finset ℕ) (ρ : Pg → ℝ)
    (cell : ℕ → A → ℝ) (bulk : A → ℝ) (top : ℕ) (cs : List ℕ) (n m : ℕ)
    (greg ggiant : ∀ p : ℕ, ZMod p → ℂ) (favorable : ℕ → Bool)
    (hn : n < cs.length) (hμ : μ n = cell ((cs.drop n).headD 0)) :
    let r := scheduledSmallLength (cs.drop (n + 1))
    let ν := scheduledRegularPrior cell bulk top (cs.drop (n + 1)) n m
    scheduledCellAmplitude value outside μ childBound pivotBound V F φ G Pg ρ
      cell bulk top cs n m greg ggiant favorable =
    movingTemplatePrimeAmplitude value outside μ childBound pivotBound V F φ G n (4 + r) m
      Pg ρ (movingTemplateRestoredPrior n r m (μ n) ν) greg ggiant favorable := by
  intro r ν
  unfold scheduledCellAmplitude
  conv_lhs => rw [drop_eq_headD_cons cs 0 n hn, scheduledRegularPrior_restore]
  rw [hμ]
  rfl

theorem scheduledCellAmplitude_next {A : Type} [Fintype A]
    (value : A → ℕ) (outside : List ℕ) (μ : ℕ → A → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState A → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (Pg : Finset ℕ) (ρ : Pg → ℝ)
    (cell : ℕ → A → ℝ) (bulk : A → ℝ) (top : ℕ) (cs : List ℕ) (n m : ℕ)
    (greg ggiant : ∀ p : ℕ, ZMod p → ℂ) (favorable : ℕ → Bool) :
    let r := scheduledSmallLength (cs.drop (n + 1))
    let ν := scheduledRegularPrior cell bulk top (cs.drop (n + 1)) n m
    movingTemplatePrimeAmplitude value outside μ childBound pivotBound V F φ G (n + 1) r m
      Pg ρ (movingTemplateDoubledPrior n r m ν) greg ggiant favorable =
    scheduledCellAmplitude value outside μ childBound pivotBound V F φ G Pg ρ
      cell bulk top cs (n + 1) m greg ggiant favorable := rfl

theorem completedCompensationPrior_cell (A B : Set ℕ) (N : ℕ) (X : ℝ)
    (hi : ℕ) (D P : Finset ℕ) (top : ℕ) (cs : List ℕ) (n : ℕ) (hn : n < cs.length) :
    completedCompensationPrior A B N X hi D P top cs n =
      primeSubsetPrior P (selectedTailCellPrimes A B N X hi D ((cs.drop n).headD 0)) := by
  exact completedCompensationPrior_used A B N X hi D P top cs n hn

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledAmplitudeAlphabet.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem scheduledCellAmplitude_initial_prime_alphabet {J : Type}
    (P Q : Finset ℕ) (hQP : Q ⊆ P) (q : J → ℕ) [∀ i, Fact (q i).Prime]
    (outside : List ℕ) (Qμ cell : ℕ → Finset ℕ) (bulk : Finset ℕ)
    (childBound pivotBound V : ℕ → ℕ)
    (b d top : ℕ) (cs : List ℕ) (cb cd : ℝ) (sl sr : Fin d → Q) (fallback : Q)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset J)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (n : ℕ) (Pg : Finset ℕ) (ρ : Pg → ℝ)
    (hμ : ∀ j, j < n → Qμ j ⊆ Q)
    (hcell : ∀ c ∈ initialSmallCellList top cs, cell c ⊆ Q) (hbulk : bulk ⊆ Q)
    (greg ggiant : ∀ p : ℕ, ZMod p → ℂ) (favorable : ℕ → Bool) :
    scheduledCellAmplitude Subtype.val outside (fun j => primeSubsetPrior P (Qμ j))
      childBound pivotBound V
      (movingOriginalLeaf Subtype.val q
        (initialMovingDataCutoff Subtype.val b d (initialSmallCellList top cs).length cb cd
          (primeAlphabetEmbedding hQP ∘ sl) (primeAlphabetEmbedding hQP ∘ sr)
          (primeAlphabetEmbedding hQP fallback)) g Dq S ψ X lo hi)
      φ G Pg ρ (fun c => primeSubsetPrior P (cell c)) (primeSubsetPrior P bulk)
      top cs n (b + b) greg ggiant favorable =
    scheduledCellAmplitude Subtype.val outside (fun j => primeSubsetPrior Q (Qμ j))
      childBound pivotBound V
      (movingOriginalLeaf Subtype.val q
        (initialMovingDataCutoff Subtype.val b d (initialSmallCellList top cs).length cb cd
          sl sr fallback) g Dq S ψ X lo hi)
      φ G Pg ρ (fun c => primeSubsetPrior Q (cell c)) (primeSubsetPrior Q bulk)
      top cs n (b + b) greg ggiant favorable := by
  unfold scheduledCellAmplitude
  rw [scheduledRegularPrior_prime, scheduledRegularPrior_prime]
  apply movingTemplatePrimeAmplitude_initial_prime_alphabet P Q hQP q outside Qμ
    childBound pivotBound V b d (initialSmallCellList top cs).length cb cd sl sr fallback
    g Dq S ψ X lo hi φ G n (scheduledSmallLength (cs.drop n)) (b + b) Pg ρ
    (scheduledRegularPrimeSets cell bulk top (cs.drop n) n (b + b)) hμ
  intro i
  rcases i with ⟨u, j | j⟩
  · exact hcell _ (scheduledSmallCell_mem_initial top cs n j)
  · exact hbulk

end Ostmann

end OAI

end
