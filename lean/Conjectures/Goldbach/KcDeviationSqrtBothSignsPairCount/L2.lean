import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationSqrtBothSignsPairCount.SupBound

/-!
Mean-square bounds on the unit interval for the smoothed prime sum and for its
major-arc model.
-/

open Complex Real MeasureTheory Set Filter Finset
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase unitMean coefficient)
open scoped BigOperators

noncomputable section

namespace KcSqrtPair

open KcWPM

/-- Bounded measurable real functions are interval integrable. -/
lemma ii_bdd_real (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C)
    (a b : ℝ) : IntervalIntegrable f MeasureTheory.volume a b := by
  have hC' : ∀ x, ‖f x‖ ≤ C := fun x => by rw [Real.norm_eq_abs]; exact hC x
  constructor
  · exact (MeasureTheory.integrable_const C).mono' hf.aestronglyMeasurable
      (MeasureTheory.ae_of_all _ hC')
  · exact (MeasureTheory.integrable_const C).mono' hf.aestronglyMeasurable
      (MeasureTheory.ae_of_all _ hC')

lemma card_winI_le (M : ℕ) {W : ℝ} (hW : 0 ≤ W) : ((winI M W).card : ℝ) ≤ 2 * W + 1 := by
  unfold winI
  rw [Nat.card_Icc]
  have h1 : M / 2 + ⌊W⌋₊ + 1 - (M / 2 - ⌊W⌋₊) ≤ 2 * ⌊W⌋₊ + 1 := by omega
  have h2 : ((M / 2 + ⌊W⌋₊ + 1 - (M / 2 - ⌊W⌋₊) : ℕ) : ℝ) ≤ ((2 * ⌊W⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h3 : (⌊W⌋₊ : ℝ) ≤ W := Nat.floor_le hW
  push_cast at h2
  linarith

/-- Parseval for a translate of the smooth window sum. -/
lemma int_norm_VΦ_shift_sq (M : ℕ) (W b : ℝ) :
    (∫ x in (0 : ℝ)..1, ‖VΦ M W (x - b)‖ ^ 2) =
      ∑ m ∈ winI M W, ‖((bumpW ((M : ℝ) / 2) W (m : ℝ) : ℝ) : ℂ)‖ ^ 2 := by
  refine KcNPS.l1_parseval_of (fun x => VΦ M W (x - b)) (winI M W)
    (fun m => ((bumpW ((M : ℝ) / 2) W (m : ℝ) : ℝ) : ℂ)) 1 one_ne_zero (-b) (fun x => ?_)
  unfold VΦ
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show (m : ℝ) * (((1 : ℤ) : ℝ) * x + -b) = (m : ℝ) * (x - b) by push_cast; ring]

lemma sum_bump_sq_le (M : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    (∑ m ∈ winI M W, ‖((bumpW ((M : ℝ) / 2) W (m : ℝ) : ℝ) : ℂ)‖ ^ 2) ≤ 2 * W + 1 := by
  have h1 : ∀ m ∈ winI M W, ‖((bumpW ((M : ℝ) / 2) W (m : ℝ) : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
    intro m _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h0 := bump_nonneg (((m : ℝ) - (M : ℝ) / 2) / W)
    have h1 := bump_le_one (((m : ℝ) - (M : ℝ) / 2) / W)
    unfold bumpW
    nlinarith
  calc (∑ m ∈ winI M W, ‖((bumpW ((M : ℝ) / 2) W (m : ℝ) : ℝ) : ℂ)‖ ^ 2)
      ≤ ∑ _m ∈ winI M W, (1 : ℝ) := Finset.sum_le_sum h1
    _ = ((winI M W).card : ℝ) := by simp
    _ ≤ 2 * W + 1 := card_winI_le M hW

/-- Mean square of the major-arc model. -/
theorem int_norm_QmodΦ_sq_le {M Q : ℕ} {W τ : ℝ} (hW : 0 ≤ W) (hQ : 1 ≤ Q)
    (hsep : 2 * τ * (Q : ℝ) ^ 2 < 1) (hQM : Q ≤ M) (hM : 2 ≤ M) :
    (∫ α in (0 : ℝ)..1, ‖QmodΦ M W Q τ α‖ ^ 2) ≤ 12 * Real.log (M : ℝ) * (2 * W + 1) := by
  classical
  set U : Finset ℕ := Finset.Icc 1 Q
  set G : ℝ → ℝ := fun α => ∑ q ∈ U, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    ‖unitMean q a‖ ^ 2 * ‖VΦ M W (α - (a : ℝ) / q)‖ ^ 2 with hG
  have hpt : ∀ α, ‖QmodΦ M W Q τ α‖ ^ 2 ≤ G α := fun α => KcNPS.l1_arcSum_sq Q τ α (VΦ M W) hsep
  have hGc : Continuous G := by
    refine continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun a _ => ?_
    exact continuous_const.mul
      (((VΦ_continuous M W).comp (continuous_id.sub continuous_const)).norm.pow 2)
  obtain ⟨CQ, hCQ⟩ := KcNPS.assembly_arcSum_bdd Q τ (VΦ M W) (3 * W + 3) (fun η => by
    have := norm_VΦ_le M (W := max W 1) (le_max_right _ _) η
    calc ‖VΦ M W η‖ ≤ ∑ m ∈ winI M W, ‖((bumpW ((M : ℝ) / 2) W (m : ℝ) : ℂ)) *
          phase ((m : ℝ) * η)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ winI M W, (1 : ℝ) := Finset.sum_le_sum fun m _ => by
          rw [norm_mul, KcWPM.norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact abs_bump_le_one _
      _ = ((winI M W).card : ℝ) := by simp
      _ ≤ 2 * W + 1 := card_winI_le M hW
      _ ≤ 3 * W + 3 := by linarith)
  have hQii : IntervalIntegrable (fun α => ‖QmodΦ M W Q τ α‖ ^ 2) volume 0 1 := by
    refine ii_bdd_real _ ((QmodΦ_measurable M Q W τ).norm.pow_const 2) (CQ ^ 2) (fun x => ?_) 0 1
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hCQ x) 2
  have hmono : (∫ α in (0 : ℝ)..1, ‖QmodΦ M W Q τ α‖ ^ 2) ≤ ∫ α in (0 : ℝ)..1, G α :=
    intervalIntegral.integral_mono_on zero_le_one hQii (hGc.intervalIntegrable 0 1)
      (fun α _ => hpt α)
  have hGint : (∫ α in (0 : ℝ)..1, G α) =
      ∑ q ∈ U, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖unitMean q a‖ ^ 2 *
          ∑ m ∈ winI M W, ‖((bumpW ((M : ℝ) / 2) W (m : ℝ) : ℝ) : ℂ)‖ ^ 2 := by
    rw [hG, intervalIntegral.integral_finsetSum (fun q _ => ?_)]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun a _ => ?_)]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [intervalIntegral.integral_const_mul, int_norm_VΦ_shift_sq]
      · exact (continuous_const.mul
          (((VΦ_continuous M W).comp (continuous_id.sub continuous_const)).norm.pow 2)).intervalIntegrable 0 1
    · exact (continuous_finsetSum _ fun a _ => continuous_const.mul
          (((VΦ_continuous M W).comp (continuous_id.sub continuous_const)).norm.pow 2)).intervalIntegrable 0 1
  rw [hGint] at hmono
  have hbump := sum_bump_sq_le M hW
  have htot := KcNPS.l1_um_total Q M hQM hM
  have hsum : (∑ q ∈ U, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖unitMean q a‖ ^ 2 *
          ∑ m ∈ winI M W, ‖((bumpW ((M : ℝ) / 2) W (m : ℝ) : ℝ) : ℂ)‖ ^ 2) ≤
      (∑ q ∈ U, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ‖unitMean q a‖ ^ 2) *
        (2 * W + 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left hbump (by positivity)
  have h2W : 0 ≤ 2 * W + 1 := by linarith
  calc (∫ α in (0 : ℝ)..1, ‖QmodΦ M W Q τ α‖ ^ 2) ≤ _ := hmono
    _ ≤ _ := hsum
    _ ≤ 12 * Real.log (M : ℝ) * (2 * W + 1) := mul_le_mul_of_nonneg_right htot h2W

lemma unitMean_one_zero : unitMean 1 0 = 1 := by
  simp [Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.unitMean,
    Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.phase]

/-- Mean square of the smoothed prime sum (Parseval plus the prime number theorem in the window). -/
theorem int_norm_WΦ_sq_le : ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (W : ℝ), Even M → 32 ≤ (M : ℝ) →
    Real.sqrt ((M : ℝ) / 2) ≤ W → W ≤ (M : ℝ) / 10 →
    (∫ α in (0 : ℝ)..1, ‖WΦ M W α‖ ^ 2) ≤
      Real.log (M : ℝ) * (3 * W + C * Real.sqrt (M : ℝ) * (Real.log (M : ℝ) + 1)) := by
  obtain ⟨C, hC, hrat⟩ := smoothed_rational_approx
  refine ⟨C, hC, ?_⟩
  intro M W hMeven hM32 hWsq hWx
  have hM0 : (0 : ℝ) < M := by linarith
  have hsq4 : (4 : ℝ) ≤ Real.sqrt ((M : ℝ) / 2) := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hW1 : 1 ≤ W := by linarith
  have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by linarith)
  -- Parseval
  have hpars : (∫ α in (0 : ℝ)..1, ‖WΦ M W α‖ ^ 2) =
      ∑ m ∈ winI M W, ‖((bumpW ((M : ℝ) / 2) W (m : ℝ) * KcNPS.w m : ℝ) : ℂ)‖ ^ 2 := by
    refine KcNPS.l1_parseval_of (WΦ M W) (winI M W)
      (fun m => ((bumpW ((M : ℝ) / 2) W (m : ℝ) * KcNPS.w m : ℝ) : ℂ)) 1 one_ne_zero 0
      (fun x => ?_)
    unfold WΦ
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (m : ℝ) * (((1 : ℤ) : ℝ) * x + 0) = (m : ℝ) * x by push_cast; ring]
  -- each weight is at most log M
  have hwle : ∀ m ∈ winI M W, KcNPS.w m ≤ Real.log (M : ℝ) := by
    intro m hm
    unfold KcNPS.w
    split_ifs with hp
    · have hmM : m ≤ M := by
        have hm2 := (Finset.mem_Icc.mp hm).2
        have hF : (⌊W⌋₊ : ℝ) ≤ W := Nat.floor_le (by linarith)
        have hF2 : ⌊W⌋₊ ≤ M / 2 := by
          have : (⌊W⌋₊ : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by
            have h1 : ((M / 2 : ℕ) : ℝ) ≥ (M : ℝ) / 2 - 1 := by
              have := Nat.div_add_mod M 2
              have hmod : M % 2 < 2 := Nat.mod_lt _ (by norm_num)
              have : ((M / 2 : ℕ) : ℝ) * 2 + ((M % 2 : ℕ) : ℝ) = (M : ℝ) := by
                exact_mod_cast (by omega : M / 2 * 2 + M % 2 = M)
              have hmodr : ((M % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : M % 2 ≤ 1)
              linarith
            linarith
          exact_mod_cast this
        omega
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hp.one_le
      exact Real.log_le_log (by linarith) (by exact_mod_cast hmM)
    · exact hlogM
  have hw0 : ∀ m, 0 ≤ KcNPS.w m := fun m => by
    unfold KcNPS.w
    split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
    · exact le_rfl
  have hterm : ∀ m ∈ winI M W,
      ‖((bumpW ((M : ℝ) / 2) W (m : ℝ) * KcNPS.w m : ℝ) : ℂ)‖ ^ 2 ≤
        Real.log (M : ℝ) * (bumpW ((M : ℝ) / 2) W (m : ℝ) * KcNPS.w m) := by
    intro m hm
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hb0 := bump_nonneg (((m : ℝ) - (M : ℝ) / 2) / W)
    have hb1 := bump_le_one (((m : ℝ) - (M : ℝ) / 2) / W)
    have hw := hwle m hm
    have hwp := hw0 m
    unfold bumpW
    have hbw : bump (((m : ℝ) - (M : ℝ) / 2) / W) * KcNPS.w m ≤ Real.log (M : ℝ) := by
      nlinarith
    have hbw0 : 0 ≤ bump (((m : ℝ) - (M : ℝ) / 2) / W) * KcNPS.w m := mul_nonneg hb0 hwp
    nlinarith
  -- the total weight is the value at zero
  have hW0 : WΦ M W 0 = ((∑ m ∈ winI M W, bumpW ((M : ℝ) / 2) W (m : ℝ) * KcNPS.w m : ℝ) : ℂ) := by
    unfold WΦ
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.phase]
  have hsum0 : 0 ≤ ∑ m ∈ winI M W, bumpW ((M : ℝ) / 2) W (m : ℝ) * KcNPS.w m :=
    Finset.sum_nonneg fun m _ => mul_nonneg (bump_nonneg _) (hw0 m)
  have hval : (∑ m ∈ winI M W, bumpW ((M : ℝ) / 2) W (m : ℝ) * KcNPS.w m) ≤
      3 * W + C * Real.sqrt (M : ℝ) * (Real.log (M : ℝ) + 1) := by
    have hb := hrat M 1 0 W 0 hMeven hM32 hWsq hWx le_rfl (by
      have : ((1 : ℕ) : ℝ) = 1 := by norm_num
      rw [this]; linarith) (by norm_num) (by norm_num)
    simp only [Nat.cast_zero, Nat.cast_one, zero_div, add_zero, abs_zero, zero_mul, one_mul,
      unitMean_one_zero] at hb
    have hV := norm_VΦ_le M hW1 0
    have htri := norm_add_le (WΦ M W 0 - VΦ M W 0) (VΦ M W 0)
    rw [sub_add_cancel] at htri
    have hnorm : ‖WΦ M W 0‖ = ∑ m ∈ winI M W, bumpW ((M : ℝ) / 2) W (m : ℝ) * KcNPS.w m := by
      rw [hW0, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsum0]
    linarith
  rw [hpars]
  calc (∑ m ∈ winI M W, ‖((bumpW ((M : ℝ) / 2) W (m : ℝ) * KcNPS.w m : ℝ) : ℂ)‖ ^ 2)
      ≤ ∑ m ∈ winI M W, Real.log (M : ℝ) * (bumpW ((M : ℝ) / 2) W (m : ℝ) * KcNPS.w m) :=
        Finset.sum_le_sum hterm
    _ = Real.log (M : ℝ) * ∑ m ∈ winI M W, bumpW ((M : ℝ) / 2) W (m : ℝ) * KcNPS.w m := by
        rw [Finset.mul_sum]
    _ ≤ Real.log (M : ℝ) * (3 * W + C * Real.sqrt (M : ℝ) * (Real.log (M : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hval hlogM

end KcSqrtPair
