import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Theta
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Arith
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Marks
import Conjectures.Goldbach.KcShiftLem45LargeSieveSmallMeasure
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Common

/-! Block H-B: Proposition 3.3 with the weight `h` (the major arcs at a fixed shift,
Section 4 of the paper), from Lemma 4.1 (`Lem41Stmt`, block H-F) and the lemmas on main:
KcShiftLem31 (divisor moment), KcShiftLem43 (few large frequencies), KcShiftLem45 (large sieve on
sets of small measure), KcShiftLem113 (weighted mean value theorem). -/

noncomputable section

open Finset MeasureTheory

namespace KcShiftTII.HB

open KcShiftTII

/-! ## A weight `ρ` as in Section 4.1 -/

def rhoF (w : ℝ) : ℝ := Real.smoothTransition (2 * w - 1) * Real.smoothTransition ((32 - w) / 16)

lemma isRho_rhoF : IsRho rhoF := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rhoF
    exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  · intro w
    unfold rhoF
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  · intro w h1 h2
    unfold rhoF
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith), mul_one]
  · intro w h
    unfold rhoF
    rcases h with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (x := (32 - w) / 16) (by linarith), mul_zero]

lemma rhoF_one {w : ℝ} (h1 : 1 ≤ w) (h2 : w ≤ 16) : rhoF w = 1 := isRho_rhoF.2.2.1 w h1 h2

/-! ## Size lemmas -/

lemma polylog_le (K c : ℝ) (hK : 0 ≤ K) (hc : 0 < c) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → c * Real.log x ^ K ≤ x := by
  set L₀ := max (max (16 * K ^ 2) (2 * |Real.log c|)) 1 with hL₀
  refine ⟨max 3 (Real.exp L₀), le_max_left _ _, fun x hx => ?_⟩
  have hxpos : 0 < x := by linarith [le_max_left 3 (Real.exp L₀)]
  set L := Real.log x with hL
  have hLL₀ : L₀ ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hxpos]; exact le_trans (le_max_right _ _) hx
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hLL₀
  have hLpos : 0 < L := by linarith
  have hsq : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hlogL : Real.log L ≤ 2 * Real.sqrt L := by
    have h1 := Real.log_le_sub_one_of_pos hsq
    rw [Real.log_sqrt hLpos.le] at h1
    linarith
  have h4K : 4 * K ≤ Real.sqrt L := by
    have : Real.sqrt (16 * K ^ 2) ≤ Real.sqrt L :=
      Real.sqrt_le_sqrt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLL₀)
    rwa [show (16 : ℝ) * K ^ 2 = (4 * K) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
  have hKL : K * Real.log L ≤ L / 2 := by
    have hss : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
    calc K * Real.log L ≤ K * (2 * Real.sqrt L) := mul_le_mul_of_nonneg_left hlogL hK
      _ = (4 * K) * Real.sqrt L / 2 := by ring
      _ ≤ Real.sqrt L * Real.sqrt L / 2 := by gcongr
      _ = L / 2 := by rw [hss]
  have hc' : Real.log c ≤ L / 2 := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLL₀
    have := le_abs_self (Real.log c)
    linarith
  calc c * L ^ K = Real.exp (Real.log c + K * Real.log L) := by
        rw [Real.exp_add, Real.exp_log hc, Real.rpow_def_of_pos hLpos, mul_comm K]
    _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
    _ = x := Real.exp_log hxpos

lemma vol_major (L A₀ : ℝ) (Y : ℕ) (hY : 1 ≤ Y) (hL : 1 ≤ L) (hA₀ : 0 < A₀) :
    volume (majorArcs L A₀ Y) ≤ ENNReal.ofReal (16 * L ^ (3 * A₀) / (Y : ℝ)) := by
  have hLA : 1 ≤ L ^ A₀ := Real.one_le_rpow hL hA₀.le
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY
  have hδ : 0 ≤ 2 * L ^ A₀ / (Y : ℝ) := by positivity
  have h := (KcThm26.MinRed.major_arc_measurable_and_vol ⌊L ^ A₀⌋₊ (2 * L ^ A₀ / (Y : ℝ)) hδ).2.2
  refine le_trans h (ENNReal.ofReal_le_ofReal ?_)
  have hQ : (⌊L ^ A₀⌋₊ : ℝ) ≤ L ^ A₀ := Nat.floor_le (by positivity)
  have h3 : L ^ (3 * A₀) = L ^ A₀ * L ^ A₀ * L ^ A₀ := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; ring_nf
  rw [h3]
  have hle : (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) ≤ L ^ A₀ * (4 * L ^ A₀) :=
    mul_le_mul hQ (by linarith) (by positivity) (by positivity)
  calc (⌊L ^ A₀⌋₊ : ℝ) * (3 * (⌊L ^ A₀⌋₊ : ℝ) + 1) * (2 * (2 * L ^ A₀ / (Y : ℝ)))
      ≤ L ^ A₀ * (4 * L ^ A₀) * (2 * (2 * L ^ A₀ / (Y : ℝ))) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 16 * (L ^ A₀ * L ^ A₀ * L ^ A₀) / (Y : ℝ) := by ring

lemma wt_zero_eq {T : ℝ} (hT : 0 < T) (s : ℝ) : wt T 0 s = ((1 + |s| / T) ^ 4)⁻¹ := by
  unfold wt
  rw [sub_zero, Real.rpow_neg (by positivity), show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

end KcShiftTII.HB
