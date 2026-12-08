import Mathlib
import Conjectures.Goldbach.VinogradovPolylogMinorSaving
import Conjectures.Goldbach.KcDeviationComparisonEquivalence.SingularWheel
import Conjectures.Goldbach.KcDeviationComparisonEquivalence.IntervalSieve
import Conjectures.Goldbach.KcDeviationComparisonEquivalence.WheelMomentPrep

namespace KcDev.WheelFourthMoment

open scoped BigOperators ComplexConjugate
open Finset Filter MeasureTheory KcDev.SingularWheel KcDev.IntervalSieve

noncomputable section
/-! ### Lemma 62: Fourth moment of gHat -/

private lemma lemma62_split_integral (z H aI bI : ℕ) :
    (∫ α in (0 : ℝ)..1, ‖gHat z aI bI α‖ ^ 4) ≤
      (∑ q ∈ Finset.Icc 1 (Qpow H),
        ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
          ∫ α in Set.Icc (0 : ℝ) 1,
            Set.indicator (majorArc H q a) (fun α => ‖gHat z aI bI α‖ ^ 4) α) +
      ∫ α in Set.Icc (0 : ℝ) 1,
        Set.indicator (Set.Icc (0 : ℝ) 1 \ MajorSet H) (fun α => ‖gHat z aI bI α‖ ^ 4) α := by
  let F : ℝ → ℝ := fun α => ‖gHat z aI bI α‖ ^ 4
  have hFcont : Continuous F := (continuous_gHat z aI bI).norm.pow 4
  have hFnonneg : ∀ α, 0 ≤ F α := fun α => by dsimp [F]; positivity
  have hFint : IntegrableOn F (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
    hFcont.continuousOn.integrableOn_Icc
  have hcover : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      F α ≤ (∑ q ∈ Finset.Icc 1 (Qpow H),
          ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
            Set.indicator (majorArc H q a) F α) +
        Set.indicator (Set.Icc (0 : ℝ) 1 \ MajorSet H) F α := by
    intro α hα
    by_cases hM : α ∈ MajorSet H
    · rw [Set.indicator_of_notMem (show α ∉ Set.Icc (0 : ℝ) 1 \ MajorSet H from fun h => h.2 hM), add_zero]
      unfold MajorSet at hM
      simp only [Set.mem_iUnion] at hM
      obtain ⟨q, hq, a, ha, harc⟩ := hM
      have hterm : F α = Set.indicator (majorArc H q a) F α :=
        (Set.indicator_of_mem harc F).symm
      rw [hterm]
      have hinner : Set.indicator (majorArc H q a) F α ≤
          ∑ a' ∈ (Finset.range (q + 1)).filter (fun a' => Nat.Coprime a' q),
            Set.indicator (majorArc H q a') F α :=
        Finset.single_le_sum (f := fun a' => Set.indicator (majorArc H q a') F α)
          (fun a' _ => Set.indicator_nonneg (fun _ _ => hFnonneg _) _) ha
      exact hinner.trans (Finset.single_le_sum
        (f := fun q' => ∑ a' ∈ (Finset.range (q' + 1)).filter (fun a' => Nat.Coprime a' q'),
          Set.indicator (majorArc H q' a') F α)
        (fun q' _ => Finset.sum_nonneg fun a' _ => Set.indicator_nonneg (fun _ _ => hFnonneg _) _) hq)
    · rw [Set.indicator_of_mem (show α ∈ Set.Icc (0 : ℝ) 1 \ MajorSet H from ⟨hα, hM⟩)]
      have hnn : 0 ≤ ∑ q ∈ Finset.Icc 1 (Qpow H),
          ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
            Set.indicator (majorArc H q a) F α :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Set.indicator_nonneg (fun _ _ => hFnonneg _) _
      linarith
  have hi_arc (q a : ℕ) : IntegrableOn (Set.indicator (majorArc H q a) F)
      (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
    hFint.indicator (measurableSet_majorArc H q a)
  have hi_sum : IntegrableOn (fun α => ∑ q ∈ Finset.Icc 1 (Qpow H),
      ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
        Set.indicator (majorArc H q a) F α) (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
    integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun a _ => hi_arc q a
  have hi_min : IntegrableOn (Set.indicator (Set.Icc (0 : ℝ) 1 \ MajorSet H) F)
      (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
    hFint.indicator (measurableSet_Icc.diff (measurableSet_MajorSet H))
  have hint_eq_set : (∫ α in (0 : ℝ)..1, F α) = ∫ α in Set.Icc (0 : ℝ) 1, F α := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  change (∫ α in (0 : ℝ)..1, F α) ≤ _
  rw [hint_eq_set]
  calc
    ∫ α in Set.Icc (0 : ℝ) 1, F α
      ≤ ∫ α in Set.Icc (0 : ℝ) 1,
          ((∑ q ∈ Finset.Icc 1 (Qpow H),
            ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
              Set.indicator (majorArc H q a) F α) +
            Set.indicator (Set.Icc (0 : ℝ) 1 \ MajorSet H) F α) :=
        MeasureTheory.setIntegral_mono_on hFint (hi_sum.add hi_min) measurableSet_Icc hcover
    _ = (∫ α in Set.Icc (0 : ℝ) 1, ∑ q ∈ Finset.Icc 1 (Qpow H),
          ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
            Set.indicator (majorArc H q a) F α) +
          ∫ α in Set.Icc (0 : ℝ) 1, Set.indicator (Set.Icc (0 : ℝ) 1 \ MajorSet H) F α :=
        MeasureTheory.integral_add hi_sum hi_min
    _ = (∑ q ∈ Finset.Icc 1 (Qpow H),
          ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
            ∫ α in Set.Icc (0 : ℝ) 1, Set.indicator (majorArc H q a) F α) +
          ∫ α in Set.Icc (0 : ℝ) 1, Set.indicator (Set.Icc (0 : ℝ) 1 \ MajorSet H) F α := by
        rw [MeasureTheory.integral_finsetSum _ (fun q _ => integrable_finsetSum _ fun a _ => hi_arc q a)]
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        exact MeasureTheory.integral_finsetSum _ (fun a _ => hi_arc q a)

private lemma lemma62_minor_integral {z H aI bI : ℕ} (hz : 2 ≤ z) (hH1000 : 1000 ≤ H)
    (hbH : bI ≤ H) (hVQ : V z ≤ Qpow H)
    (hMinAbs : (36 * (z : ℝ) ^ 2) * (1 + (V z : ℝ) ^ 2) ≤ (Real.log (H : ℝ)) ^ 2)
    (hSI_minor : ∀ α ∈ Set.Icc (0 : ℝ) 1, α ∉ MajorSet H →
      ‖SI aI bI α‖ ≤ 2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 2) :
    (∫ α in Set.Icc (0 : ℝ) 1,
      Set.indicator (Set.Icc (0 : ℝ) 1 \ MajorSet H) (fun α => ‖gHat z aI bI α‖ ^ 4) α) ≤
      ((H : ℝ) ^ 3) / ((z : ℝ) ^ 2) := by
  let F : ℝ → ℝ := fun α => ‖gHat z aI bI α‖ ^ 4
  have hHpos : 0 < H := by omega
  have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hHpos
  have hLpos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hL1 : 1 ≤ Real.log (H : ℝ) := by
    have : Real.exp 1 ≤ (H : ℝ) := by
      have : (1000 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1000
      linarith [Real.exp_one_lt_d9]
    simpa using Real.log_le_log (Real.exp_pos 1) this
  have hQ_ge : (Real.log (H : ℝ)) ^ 14 ≤ (Qpow H : ℝ) := by
    have hlog_le_dyadic : Real.log (H : ℝ) ≤ (Nat.log 2 (H + 2) : ℝ) := by
      let k := Nat.log 2 (H + 2)
      have hk : 3 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
      have hpow : H < 2 ^ (k + 1) := by
        have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (H + 2); dsimp [k]; omega
      have hl := Real.log_le_log hHR (show (H : ℝ) ≤ (2 : ℝ) ^ (k + 1) by exact_mod_cast hpow.le)
      rw [Real.log_pow] at hl; push_cast at hl
      have hlog2 : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
      have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hstep : ((k : ℝ) + 1) * Real.log 2 ≤ ((k : ℝ) + 1) * (3 / 4) := by gcongr
      linarith
    unfold Qpow GoldbachMajorArc.Polylog.cutoff
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ hLpos.le hlog_le_dyadic 14
  have hQpos : (0 : ℝ) < (Qpow H : ℝ) :=
    lt_of_lt_of_le (show (0 : ℝ) < (V z : ℝ) by exact_mod_cast V_pos z)
      (show (V z : ℝ) ≤ (Qpow H : ℝ) by exact_mod_cast hVQ)
  have hFint : IntegrableOn F (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
    ((continuous_gHat z aI bI).norm.pow 4).continuousOn.integrableOn_Icc
  have hpt : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      Set.indicator (Set.Icc (0 : ℝ) 1 \ MajorSet H) F α ≤
        (3 * (H : ℝ) / (Real.log (H : ℝ)) ^ 2) ^ 2 * ‖gHat z aI bI α‖ ^ 2 := by
    intro α hα
    by_cases hM : α ∈ MajorSet H
    · rw [Set.indicator_of_notMem (show α ∉ Set.Icc (0 : ℝ) 1 \ MajorSet H from fun h => h.2 hM)]
      positivity
    · rw [Set.indicator_of_mem (show α ∈ Set.Icc (0 : ℝ) 1 \ MajorSet H from ⟨hα, hM⟩)]
      dsimp [F]
      have hS := hSI_minor α hα hM
      have hB1 := BI_minor_arc_bound (aI := aI) (bI := bI) hHpos hVQ hα hM
      have hB : ‖BI z aI bI α‖ ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ 2 := by
        refine hB1.trans ?_
        have hVleQ : (V z : ℝ) * (Real.log (H : ℝ)) ^ 2 ≤ 2 * (Qpow H : ℝ) := by
          have h1 : (V z : ℝ) ≤ (Real.log (H : ℝ)) ^ 2 := by
            have hsq : (V z : ℝ) ^ 2 ≤ (36 * (z : ℝ) ^ 2) * (1 + (V z : ℝ) ^ 2) := by
              have hz1 : (1 : ℝ) ≤ 36 * (z : ℝ) ^ 2 := by
                have hz2 : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
                nlinarith only [hz2]
              nlinarith only [hz1, sq_nonneg (V z : ℝ)]
            have hle : (V z : ℝ) ≤ (V z : ℝ) ^ 2 := by
              have hV1 : (1 : ℝ) ≤ (V z : ℝ) := by exact_mod_cast V_pos z
              nlinarith
            linarith
          calc
            (V z : ℝ) * (Real.log (H : ℝ)) ^ 2 ≤ (Real.log (H : ℝ)) ^ 2 * (Real.log (H : ℝ)) ^ 2 := by gcongr
            _ = (Real.log (H : ℝ)) ^ 4 := by ring
            _ ≤ (Real.log (H : ℝ)) ^ 14 := pow_le_pow_right₀ hL1 (by omega)
            _ ≤ 2 * (Qpow H : ℝ) := by linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_right hVleQ hHR.le]
      have hG : ‖gHat z aI bI α‖ ≤ 3 * (H : ℝ) / (Real.log (H : ℝ)) ^ 2 := by
        unfold gHat
        calc
          ‖SI aI bI α - BI z aI bI α‖ ≤ ‖SI aI bI α‖ + ‖BI z aI bI α‖ := norm_sub_le _ _
          _ ≤ 2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 2 + (H : ℝ) / (Real.log (H : ℝ)) ^ 2 := by linarith
          _ = 3 * (H : ℝ) / (Real.log (H : ℝ)) ^ 2 := by ring
      have hG2 : ‖gHat z aI bI α‖ ^ 2 ≤ (3 * (H : ℝ) / (Real.log (H : ℝ)) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hG 2
      calc
        ‖gHat z aI bI α‖ ^ 4 = ‖gHat z aI bI α‖ ^ 2 * ‖gHat z aI bI α‖ ^ 2 := by ring
        _ ≤ (3 * (H : ℝ) / (Real.log (H : ℝ)) ^ 2) ^ 2 * ‖gHat z aI bI α‖ ^ 2 := by gcongr
  have hL2 : (∫ α in (0 : ℝ)..1, ‖gHat z aI bI α‖ ^ 2) ≤
      2 * (H : ℝ) * ((Real.log (H : ℝ)) ^ 2 * (1 + (V z : ℝ) ^ 2)) := by
    have hg_sum : ∀ α : ℝ, gHat z aI bI α =
        ∑ t ∈ Finset.Ioc aI bI, ((w t - betaV z t : ℝ) : ℂ) * ePhase ((t : ℝ) * α) := by
      intro α
      unfold gHat SI BI
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      push_cast; ring
    simp_rw [hg_sum]
    rw [parseval_finset_nat]
    calc
      ∑ t ∈ Finset.Ioc aI bI, ‖((w t - betaV z t : ℝ) : ℂ)‖ ^ 2
        = ∑ t ∈ Finset.Ioc aI bI, (w t - betaV z t) ^ 2 := by
          refine Finset.sum_congr rfl fun t _ => by
            rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _t ∈ Finset.Ioc aI bI, (2 * ((Real.log (H : ℝ)) ^ 2 + (V z : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have htH : t ≤ H := (Finset.mem_Ioc.mp ht).2.trans hbH
          have hw : w t ≤ Real.log (H : ℝ) := w_le_log (by exact_mod_cast htH) (by exact_mod_cast hHpos)
          have hb : betaV z t ≤ (V z : ℝ) :=
            (betaV_le_ratio z t).trans (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast V_totient_pos z))
          have hw2 : (w t) ^ 2 ≤ (Real.log (H : ℝ)) ^ 2 := pow_le_pow_left₀ (w_nonneg t) hw 2
          have hb2 : (betaV z t) ^ 2 ≤ (V z : ℝ) ^ 2 := pow_le_pow_left₀ (betaV_nonneg z t) hb 2
          nlinarith only [hw2, hb2, sq_nonneg (w t + betaV z t)]
      _ = ((bI - aI : ℕ) : ℝ) * (2 * ((Real.log (H : ℝ)) ^ 2 + (V z : ℝ) ^ 2)) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ ≤ (H : ℝ) * (2 * ((Real.log (H : ℝ)) ^ 2 * (1 + (V z : ℝ) ^ 2))) := by
          have hba : ((bI - aI : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Nat.sub_le bI aI).trans hbH
          have hL2ge1 : 1 ≤ (Real.log (H : ℝ)) ^ 2 := by nlinarith only [hL1]
          have hV2 : (V z : ℝ) ^ 2 ≤ (Real.log (H : ℝ)) ^ 2 * (V z : ℝ) ^ 2 := by
            nlinarith only [hL2ge1, sq_nonneg (V z : ℝ)]
          have hsum_le : (Real.log (H : ℝ)) ^ 2 + (V z : ℝ) ^ 2 ≤
              (Real.log (H : ℝ)) ^ 2 * (1 + (V z : ℝ) ^ 2) := by linarith
          gcongr
      _ = 2 * (H : ℝ) * ((Real.log (H : ℝ)) ^ 2 * (1 + (V z : ℝ) ^ 2)) := by ring
  have hi_min : IntegrableOn (Set.indicator (Set.Icc (0 : ℝ) 1 \ MajorSet H) F)
      (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
    hFint.indicator (measurableSet_Icc.diff (measurableSet_MajorSet H))
  have hi_g2 : IntegrableOn (fun α => (3 * (H : ℝ) / (Real.log (H : ℝ)) ^ 2) ^ 2 * ‖gHat z aI bI α‖ ^ 2)
      (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
    (continuous_const.mul ((continuous_gHat z aI bI).norm.pow 2)).continuousOn.integrableOn_Icc
  change (∫ α in Set.Icc (0 : ℝ) 1, Set.indicator (Set.Icc (0 : ℝ) 1 \ MajorSet H) F α) ≤ _
  calc
    ∫ α in Set.Icc (0 : ℝ) 1, Set.indicator (Set.Icc (0 : ℝ) 1 \ MajorSet H) F α
      ≤ ∫ α in Set.Icc (0 : ℝ) 1, (3 * (H : ℝ) / (Real.log (H : ℝ)) ^ 2) ^ 2 * ‖gHat z aI bI α‖ ^ 2 :=
        MeasureTheory.setIntegral_mono_on hi_min hi_g2 measurableSet_Icc hpt
    _ = (3 * (H : ℝ) / (Real.log (H : ℝ)) ^ 2) ^ 2 * ∫ α in (0 : ℝ)..1, ‖gHat z aI bI α‖ ^ 2 := by
        rw [MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le (by norm_num),
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    _ ≤ (3 * (H : ℝ) / (Real.log (H : ℝ)) ^ 2) ^ 2 *
          (2 * (H : ℝ) * ((Real.log (H : ℝ)) ^ 2 * (1 + (V z : ℝ) ^ 2))) := by gcongr
    _ = 18 * (1 + (V z : ℝ) ^ 2) * (H : ℝ) ^ 3 / (Real.log (H : ℝ)) ^ 2 := by
        field_simp [hLpos.ne']; ring
    _ ≤ ((H : ℝ) ^ 3) / ((z : ℝ) ^ 2) := by
        have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h18 : 18 * (1 + (V z : ℝ) ^ 2) * (z : ℝ) ^ 2 ≤ (Real.log (H : ℝ)) ^ 2 := by
          have : 0 ≤ (z : ℝ) ^ 2 * (1 + (V z : ℝ) ^ 2) := by positivity
          linarith
        nlinarith only [h18, pow_pos hHR 3]

private lemma lemma62_major_arc_bound {z H aI bI q a : ℕ} {Menv : ℝ}
    (hMenv : 0 < Menv) (hH1000 : 1000 ≤ H) (hab : aI ≤ bI) (hbH : bI ≤ H)
    (hq1 : 1 ≤ q) (hqQ : q ≤ Qpow H) (hcop : Nat.Coprime a q)
    (hprefH : GoldbachMajorArc.prefixError H ((a : ℝ) / (q : ℝ)) (GoldbachMajorArc.unitMean q a) ≤
      (q : ℝ) * GoldbachMajorArc.Polylog.errorEnvelope 14 26 Menv H)
    (hsavH : (Real.log (H : ℝ)) ^ 26 * GoldbachMajorArc.Polylog.errorEnvelope 14 26 Menv H / (H : ℝ) < 1)
    (hL100 : 100000 ≤ Real.log (H : ℝ))
    (hQhalf : (4 * Real.log (H : ℝ)) ^ 14 ≤ (H : ℝ) / 2)
    (hVerr : (Qpow H : ℝ) * ((V z : ℝ) + 1) ^ 2 * (Real.log (H : ℝ)) ^ 12 ≤ (H : ℝ)) :
    (∫ α in Set.Icc (0 : ℝ) 1,
      Set.indicator (majorArc H q a) (fun α => ‖gHat z aI bI α‖ ^ 4) α) ≤
      8 * (if Squarefree q ∧ ¬ q ∣ V z then ((1 : ℝ) / ((q.totient : ℝ) ^ 4)) * ((H : ℝ) ^ 3) else 0) +
      16 * ((Qpow H : ℝ) / ((q : ℝ) * (H : ℝ))) * (2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 10) ^ 4 := by
  let F : ℝ → ℝ := fun α => ‖gHat z aI bI α‖ ^ 4
  have hFcont : Continuous F := (continuous_gHat z aI bI).norm.pow 4
  have hFnonneg : ∀ α, 0 ≤ F α := fun α => by dsimp [F]; positivity
  have hHpos : 0 < H := by omega
  have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hHpos
  have hLpos : 0 < Real.log (H : ℝ) := by linarith
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hQ_le : (Qpow H : ℝ) ≤ (4 * Real.log (H : ℝ)) ^ 14 :=
    GoldbachMajorArc.Polylog.cutoff_le_log 14 (by omega)
  have hmajor_pt : ∀ β : ℝ, |β| ≤ (Qpow H : ℝ) / ((q : ℝ) * (H : ℝ)) →
      ‖gHat z aI bI ((a : ℝ) / (q : ℝ) + β) -
        (if q ∣ V z then (0 : ℂ) else GoldbachMajorArc.unitMean q a) * I0 aI bI β‖ ≤
      2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 10 := by
    intro β hβ
    have hHβ : (H : ℝ) * |β| ≤ (Qpow H : ℝ) / (q : ℝ) := by
      have hm := (le_div_iff₀ (mul_pos hqR hHR)).mp hβ
      rw [le_div_iff₀ hqR]
      linarith
    have hqHβ : (q : ℝ) * (1 + 2 * Real.pi * (H : ℝ) * |β|) ≤ 8 * (Qpow H : ℝ) := by
      have h1 : (q : ℝ) * (2 * Real.pi * ((H : ℝ) * |β|)) ≤ 2 * Real.pi * (Qpow H : ℝ) := by
        have := mul_le_mul_of_nonneg_left hHβ (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (q : ℝ))
        have hcancel : 2 * Real.pi * (q : ℝ) * ((Qpow H : ℝ) / (q : ℝ)) = 2 * Real.pi * (Qpow H : ℝ) := by
          field_simp [hqR.ne']
        linarith
      have hqQ' : (q : ℝ) ≤ (Qpow H : ℝ) := by exact_mod_cast hqQ
      have hpi : Real.pi < 3.5 := by linarith [Real.pi_lt_d2]
      nlinarith only [h1, hqQ', hpi, show (0 : ℝ) ≤ (Qpow H : ℝ) by positivity]
    have hSI_err : ‖SI aI bI ((a : ℝ) / (q : ℝ) + β) - GoldbachMajorArc.unitMean q a * I0 aI bI β‖ ≤
        (H : ℝ) / (Real.log (H : ℝ)) ^ 10 := by
      have hs1 := SI_major_arc_approx (q := q) (a := a) hab hbH β
      have henv0 : 0 ≤ GoldbachMajorArc.Polylog.errorEnvelope 14 26 Menv H := by
        unfold GoldbachMajorArc.Polylog.errorEnvelope; positivity
      have hstep : 2 * GoldbachMajorArc.prefixError H ((a : ℝ) / (q : ℝ)) (GoldbachMajorArc.unitMean q a) *
          (1 + 2 * Real.pi * (H : ℝ) * |β|) ≤
          16 * (Qpow H : ℝ) * GoldbachMajorArc.Polylog.errorEnvelope 14 26 Menv H := by
        calc
          2 * GoldbachMajorArc.prefixError H ((a : ℝ) / (q : ℝ)) (GoldbachMajorArc.unitMean q a) *
              (1 + 2 * Real.pi * (H : ℝ) * |β|)
            ≤ 2 * ((q : ℝ) * GoldbachMajorArc.Polylog.errorEnvelope 14 26 Menv H) *
                (1 + 2 * Real.pi * (H : ℝ) * |β|) := by gcongr
          _ = 2 * ((q : ℝ) * (1 + 2 * Real.pi * (H : ℝ) * |β|)) *
                GoldbachMajorArc.Polylog.errorEnvelope 14 26 Menv H := by ring
          _ ≤ 2 * (8 * (Qpow H : ℝ)) * GoldbachMajorArc.Polylog.errorEnvelope 14 26 Menv H := by gcongr
          _ = 16 * (Qpow H : ℝ) * GoldbachMajorArc.Polylog.errorEnvelope 14 26 Menv H := by ring
      refine hs1.trans (hstep.trans ?_)
      have henv_lt : (Real.log (H : ℝ)) ^ 26 *
          GoldbachMajorArc.Polylog.errorEnvelope 14 26 Menv H < (H : ℝ) :=
        (div_lt_one hHR).mp hsavH
      have h16Q : 16 * (Qpow H : ℝ) ≤ (Real.log (H : ℝ)) ^ 16 := by
        have h4 : 16 * (4 : ℝ) ^ 14 ≤ (Real.log (H : ℝ)) ^ 2 := by
          have h1 : (16 : ℝ) * (4 : ℝ) ^ 14 ≤ (100000 : ℝ) ^ 2 := by norm_num
          have h2 : (100000 : ℝ) ^ 2 ≤ (Real.log (H : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hL100 2
          linarith
        calc
          16 * (Qpow H : ℝ) ≤ 16 * (4 * Real.log (H : ℝ)) ^ 14 := by gcongr
          _ = (16 * (4 : ℝ) ^ 14) * (Real.log (H : ℝ)) ^ 14 := by rw [mul_pow]; ring
          _ ≤ (Real.log (H : ℝ)) ^ 2 * (Real.log (H : ℝ)) ^ 14 := by gcongr
          _ = (Real.log (H : ℝ)) ^ 16 := by ring
      rw [le_div_iff₀ (by positivity)]
      calc
        16 * (Qpow H : ℝ) * GoldbachMajorArc.Polylog.errorEnvelope 14 26 Menv H * (Real.log (H : ℝ)) ^ 10
          ≤ (Real.log (H : ℝ)) ^ 16 * GoldbachMajorArc.Polylog.errorEnvelope 14 26 Menv H *
              (Real.log (H : ℝ)) ^ 10 := by gcongr
        _ = (Real.log (H : ℝ)) ^ 26 * GoldbachMajorArc.Polylog.errorEnvelope 14 26 Menv H := by ring
        _ ≤ (H : ℝ) := henv_lt.le
    have hBI_err : ‖BI z aI bI ((a : ℝ) / (q : ℝ) + β) -
        (if q ∣ V z then GoldbachMajorArc.unitMean q a else 0) * I0 aI bI β‖ ≤
        (H : ℝ) / (Real.log (H : ℝ)) ^ 10 := by
      have hb1 := BI_major_arc_approx (z := z) hq1 hcop hab β
      have hbH' : (bI : ℝ) ≤ (H : ℝ) := by exact_mod_cast hbH
      have hstep : 2 * ((q * V z : ℕ) : ℝ) * ((V z : ℝ) + 1) * (1 + 2 * Real.pi * (bI : ℝ) * |β|) ≤
          16 * (Qpow H : ℝ) * ((V z : ℝ) + 1) ^ 2 := by
        have hVle : (V z : ℝ) ≤ (V z : ℝ) + 1 := by linarith
        have hfac : 1 + 2 * Real.pi * (bI : ℝ) * |β| ≤ 1 + 2 * Real.pi * (H : ℝ) * |β| := by gcongr
        calc
          2 * ((q * V z : ℕ) : ℝ) * ((V z : ℝ) + 1) * (1 + 2 * Real.pi * (bI : ℝ) * |β|)
            = 2 * ((q : ℝ) * (1 + 2 * Real.pi * (bI : ℝ) * |β|)) * ((V z : ℝ) * ((V z : ℝ) + 1)) := by
              push_cast; ring
          _ ≤ 2 * ((q : ℝ) * (1 + 2 * Real.pi * (H : ℝ) * |β|)) * (((V z : ℝ) + 1) * ((V z : ℝ) + 1)) := by
              gcongr
          _ ≤ 2 * (8 * (Qpow H : ℝ)) * (((V z : ℝ) + 1) * ((V z : ℝ) + 1)) := by gcongr
          _ = 16 * (Qpow H : ℝ) * ((V z : ℝ) + 1) ^ 2 := by ring
      refine hb1.trans (hstep.trans ?_)
      rw [le_div_iff₀ (by positivity)]
      have h16L : (16 : ℝ) ≤ (Real.log (H : ℝ)) ^ 2 := by nlinarith only [hL100]
      calc
        16 * (Qpow H : ℝ) * ((V z : ℝ) + 1) ^ 2 * (Real.log (H : ℝ)) ^ 10
          ≤ (Real.log (H : ℝ)) ^ 2 * (Qpow H : ℝ) * ((V z : ℝ) + 1) ^ 2 * (Real.log (H : ℝ)) ^ 10 := by gcongr
        _ = (Qpow H : ℝ) * ((V z : ℝ) + 1) ^ 2 * (Real.log (H : ℝ)) ^ 12 := by ring
        _ ≤ (H : ℝ) := hVerr
    have hsub_eq : gHat z aI bI ((a : ℝ) / (q : ℝ) + β) -
        (if q ∣ V z then (0 : ℂ) else GoldbachMajorArc.unitMean q a) * I0 aI bI β =
        (SI aI bI ((a : ℝ) / (q : ℝ) + β) - GoldbachMajorArc.unitMean q a * I0 aI bI β) -
        (BI z aI bI ((a : ℝ) / (q : ℝ) + β) -
          (if q ∣ V z then GoldbachMajorArc.unitMean q a else 0) * I0 aI bI β) := by
      unfold gHat
      split_ifs <;> ring
    rw [hsub_eq]
    calc
      ‖_ - _‖ ≤ _ + _ := norm_sub_le _ _
      _ ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ 10 + (H : ℝ) / (Real.log (H : ℝ)) ^ 10 := by linarith
      _ = 2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 10 := by ring
  let Wq : ℝ := (Qpow H : ℝ) / ((q : ℝ) * (H : ℝ))
  have hWq_pos : 0 ≤ Wq := by positivity
  have hWq_half : Wq ≤ 1 / 2 := by
    dsimp [Wq]
    have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (Qpow H : ℝ) ≤ (H : ℝ) / 2 := hQ_le.trans hQhalf
    nlinarith only [h1, hq1R, hHR]
  have hstep1 : (∫ α in Set.Icc (0 : ℝ) 1, Set.indicator (majorArc H q a) F α) ≤
      ∫ β in (-Wq)..Wq, F ((a : ℝ) / (q : ℝ) + β) := by
    let r := (a : ℝ) / (q : ℝ)
    have hsub_arc : majorArc H q a ⊆ Set.Icc (r - Wq) (r + Wq) := by
      intro α hα
      have h2 : |α - r| ≤ Wq := hα.2
      exact ⟨by linarith [(abs_le.mp h2).1], by linarith [(abs_le.mp h2).2]⟩
    have hshift_int : (∫ β in (-Wq)..Wq, F (r + β)) = ∫ α in Set.Icc (r - Wq) (r + Wq), F α := by
      rw [intervalIntegral.integral_comp_add_left F r,
        show r + -Wq = r - Wq by ring,
        intervalIntegral.integral_of_le (by linarith),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [hshift_int, MeasureTheory.setIntegral_indicator (measurableSet_majorArc H q a)]
    exact MeasureTheory.setIntegral_mono_set (hFcont.continuousOn.integrableOn_Icc)
      (MeasureTheory.ae_of_all _ hFnonneg)
      (MeasureTheory.ae_of_all _ fun α hα => hsub_arc hα.2)
  refine hstep1.trans ?_
  let c : ℂ := if q ∣ V z then (0 : ℂ) else GoldbachMajorArc.unitMean q a
  have hpow4_split : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
    intro x y hx hy
    nlinarith only [hx, hy, sq_nonneg (x - y), sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x + y)]
  have hpt4 : ∀ β ∈ Set.Icc (-Wq) Wq,
      F ((a : ℝ) / (q : ℝ) + β) ≤
        8 * (‖c‖ ^ 4 * ‖I0 aI bI β‖ ^ 4) + 8 * (2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 10) ^ 4 := by
    intro β hβ
    have habs : |β| ≤ Wq := abs_le.mpr hβ
    have herr := hmajor_pt β habs
    dsimp [F]
    have htri : ‖gHat z aI bI ((a : ℝ) / (q : ℝ) + β)‖ ≤
        ‖c‖ * ‖I0 aI bI β‖ + 2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 10 := by
      have h1 := norm_add_le (gHat z aI bI ((a : ℝ) / (q : ℝ) + β) - c * I0 aI bI β) (c * I0 aI bI β)
      rw [sub_add_cancel, norm_mul] at h1
      linarith
    have h4 := pow_le_pow_left₀ (norm_nonneg _) htri 4
    have hsp := hpow4_split (‖c‖ * ‖I0 aI bI β‖) (2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 10)
      (by positivity) (by positivity)
    rw [mul_pow] at hsp
    linarith
  have hi_lhs : IntervalIntegrable (fun β => F ((a : ℝ) / (q : ℝ) + β)) MeasureTheory.volume (-Wq) Wq :=
    (hFcont.comp (continuous_const.add continuous_id)).intervalIntegrable (-Wq) Wq
  have hi_main : IntervalIntegrable (fun β => 8 * (‖c‖ ^ 4 * ‖I0 aI bI β‖ ^ 4)) MeasureTheory.volume (-Wq) Wq :=
    (continuous_const.mul (continuous_const.mul ((continuous_I0 aI bI).norm.pow 4))).intervalIntegrable (-Wq) Wq
  have hi_err : IntervalIntegrable (fun _ : ℝ => 8 * (2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 10) ^ 4)
      MeasureTheory.volume (-Wq) Wq := continuous_const.intervalIntegrable (-Wq) Wq
  calc
    ∫ β in (-Wq)..Wq, F ((a : ℝ) / (q : ℝ) + β)
      ≤ ∫ β in (-Wq)..Wq, (8 * (‖c‖ ^ 4 * ‖I0 aI bI β‖ ^ 4) +
          8 * (2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 10) ^ 4) :=
        intervalIntegral.integral_mono_on (by linarith) hi_lhs (hi_main.add hi_err) hpt4
    _ = 8 * ‖c‖ ^ 4 * (∫ β in (-Wq)..Wq, ‖I0 aI bI β‖ ^ 4) +
          16 * Wq * (2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 10) ^ 4 := by
        rw [intervalIntegral.integral_add hi_main hi_err, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        ring
    _ ≤ 8 * ‖c‖ ^ 4 * (∫ β in (-(1 / 2) : ℝ)..(1 / 2), ‖I0 aI bI β‖ ^ 4) +
          16 * Wq * (2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 10) ^ 4 := by
        gcongr
        exact intervalIntegral.integral_mono_interval (neg_le_neg hWq_half) (by linarith) hWq_half
          (Eventually.of_forall fun _ => by positivity)
          (((continuous_I0 aI bI).norm.pow 4).intervalIntegrable _ _)
    _ ≤ 8 * ‖c‖ ^ 4 * ((H : ℝ) ^ 3) +
          16 * Wq * (2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 10) ^ 4 := by
        gcongr
        refine (integral_I0_fourth_le aI bI hab).trans ?_
        exact pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast (Nat.sub_le bI aI).trans hbH) 3
    _ = 8 * (if Squarefree q ∧ ¬ q ∣ V z then ((1 : ℝ) / ((q.totient : ℝ) ^ 4)) * ((H : ℝ) ^ 3) else 0) +
          16 * Wq * (2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 10) ^ 4 := by
        congr 1
        dsimp [c]
        by_cases hqV : q ∣ V z
        · simp [hqV]
        · rw [ite_eq_right hqV, norm_unitMean_eq hq1 hcop]
          by_cases hsq : Squarefree q
          · simp [hqV, hsq, mul_assoc]
          · simp [hqV, hsq]

private lemma lemma62_major_sum_bound {z H : ℕ} (hz : 2 ≤ z) (hH1000 : 1000 ≤ H)
    (hL100 : 100000 ≤ Real.log (H : ℝ))
    (hMajAbs : (4 : ℝ) ^ 33 * (z : ℝ) ^ 2 ≤ (Real.log (H : ℝ)) ^ 12) :
    (∑ q ∈ Finset.Icc 1 (Qpow H),
      ∑ _a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
        (8 * (if Squarefree q ∧ ¬ q ∣ V z then ((1 : ℝ) / ((q.totient : ℝ) ^ 4)) * ((H : ℝ) ^ 3) else 0) +
         16 * ((Qpow H : ℝ) / ((q : ℝ) * (H : ℝ))) * (2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 10) ^ 4)) ≤
      120 * ((H : ℝ) ^ 3) / ((z : ℝ) ^ 2) := by
  have hHpos : 0 < H := by omega
  have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hHpos
  have hLpos : 0 < Real.log (H : ℝ) := by linarith
  have hQ_le : (Qpow H : ℝ) ≤ (4 * Real.log (H : ℝ)) ^ 14 :=
    GoldbachMajorArc.Polylog.cutoff_le_log 14 (by omega)
  simp_rw [Finset.sum_add_distrib]
  have hmain_part :
      (∑ q ∈ Finset.Icc 1 (Qpow H),
        ∑ _a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
          8 * (if Squarefree q ∧ ¬ q ∣ V z then ((1 : ℝ) / ((q.totient : ℝ) ^ 4)) * ((H : ℝ) ^ 3) else 0)) ≤
        119 * ((H : ℝ) ^ 3) / ((z : ℝ) ^ 2) := by
    have hcard_a (q : ℕ) (hq : 1 ≤ q) (hndvd : ¬ q ∣ V z) :
        ((Finset.range (q + 1)).filter (fun a => Nat.Coprime a q)).card = q.totient := by
      have hq2 : 2 ≤ q := by
        by_contra hlt
        have hq1 : q = 1 := by omega
        exact hndvd (hq1 ▸ one_dvd _)
      have hfilt : (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q) =
          (Finset.range q).filter (fun a => Nat.Coprime a q) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hlt, hc⟩
          refine ⟨?_, hc⟩
          by_contra hge
          have haq : a = q := by omega
          rw [haq] at hc
          have : q = 1 := by simpa using hc
          omega
        · rintro ⟨hlt, hc⟩; exact ⟨by omega, hc⟩
      rw [hfilt, Nat.totient_eq_card_coprime]
      congr 1; ext a; simp only [Finset.mem_filter]; exact and_congr_right fun _ => Nat.coprime_comm
    calc
      ∑ q ∈ Finset.Icc 1 (Qpow H),
          ∑ _a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
            8 * (if Squarefree q ∧ ¬ q ∣ V z then ((1 : ℝ) / ((q.totient : ℝ) ^ 4)) * ((H : ℝ) ^ 3) else 0)
        = 8 * (H : ℝ) ^ 3 * ∑ q ∈ (Finset.Icc 1 (Qpow H)).filter (fun q => Squarefree q ∧ ¬ q ∣ V z),
            (1 : ℝ) / ((q.totient : ℝ) ^ 3) := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hq1 := (Finset.mem_Icc.mp hq).1
          by_cases hc : Squarefree q ∧ ¬ q ∣ V z
          · rw [ite_eq_left hc, ite_eq_left hc, Finset.sum_const, hcard_a q hq1 hc.2, nsmul_eq_mul]
            have hφ : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq1).ne'
            field_simp [hφ]
          · simp [hc]
      _ ≤ 8 * (H : ℝ) ^ 3 * (2 * Real.exp 2 / ((z : ℝ) ^ 2)) := by
          gcongr
          exact sum_inv_totient_cube_not_dvd_V_le hz
      _ = 16 * Real.exp 2 * ((H : ℝ) ^ 3) / ((z : ℝ) ^ 2) := by ring
      _ ≤ 119 * ((H : ℝ) ^ 3) / ((z : ℝ) ^ 2) := by
          have he2 : Real.exp 2 < 7.4 := by
            have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
            have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            nlinarith only [h1, h2, Real.exp_pos 1]
          gcongr
          linarith
  have herr_part :
      (∑ q ∈ Finset.Icc 1 (Qpow H),
        ∑ _a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
          16 * ((Qpow H : ℝ) / ((q : ℝ) * (H : ℝ))) * (2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 10) ^ 4) ≤
        ((H : ℝ) ^ 3) / ((z : ℝ) ^ 2) := by
    calc
      ∑ q ∈ Finset.Icc 1 (Qpow H),
          ∑ _a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
            16 * ((Qpow H : ℝ) / ((q : ℝ) * (H : ℝ))) * (2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 10) ^ 4
        ≤ ∑ q ∈ Finset.Icc 1 (Qpow H),
            ((q + 1 : ℕ) : ℝ) * (16 * ((Qpow H : ℝ) / ((q : ℝ) * (H : ℝ))) *
              (2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 10) ^ 4) := by
          refine Finset.sum_le_sum fun q _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (q + 1))
      _ ≤ ∑ _q ∈ Finset.Icc 1 (Qpow H),
            32 * ((Qpow H : ℝ) / (H : ℝ)) * (2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 10) ^ 4 := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
          have hq2 : ((q + 1 : ℕ) : ℝ) / (q : ℝ) ≤ 2 := by
            push_cast
            rw [div_le_iff₀ (by linarith)]
            linarith
          have heq : ((q + 1 : ℕ) : ℝ) * (16 * ((Qpow H : ℝ) / ((q : ℝ) * (H : ℝ))) *
              (2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 10) ^ 4) =
              (((q + 1 : ℕ) : ℝ) / (q : ℝ)) * (16 * ((Qpow H : ℝ) / (H : ℝ)) *
              (2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 10) ^ 4) := by
            field_simp [show (q : ℝ) ≠ 0 by linarith]
          rw [heq]
          have hpos : 0 ≤ 16 * ((Qpow H : ℝ) / (H : ℝ)) * (2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 10) ^ 4 := by
            positivity
          nlinarith only [hq2, hpos]
      _ = (Qpow H : ℝ) * (32 * ((Qpow H : ℝ) / (H : ℝ)) * (2 * (H : ℝ) / (Real.log (H : ℝ)) ^ 10) ^ 4) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = 512 * (Qpow H : ℝ) ^ 2 * (H : ℝ) ^ 3 / (Real.log (H : ℝ)) ^ 40 := by
          field_simp [hHR.ne', hLpos.ne']
          ring
      _ ≤ 512 * ((4 * Real.log (H : ℝ)) ^ 14) ^ 2 * (H : ℝ) ^ 3 / (Real.log (H : ℝ)) ^ 40 := by gcongr
      _ = 512 * (4 : ℝ) ^ 28 * (H : ℝ) ^ 3 / (Real.log (H : ℝ)) ^ 12 := by
          rw [mul_pow, mul_pow]
          field_simp [hLpos.ne']
      _ ≤ ((H : ℝ) ^ 3) / ((z : ℝ) ^ 2) := by
          have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h512 : (512 : ℝ) * (4 : ℝ) ^ 28 ≤ (4 : ℝ) ^ 33 := by
            have h1 : (512 : ℝ) ≤ (4 : ℝ) ^ 5 := by norm_num
            have h2 : (4 : ℝ) ^ 5 * (4 : ℝ) ^ 28 = (4 : ℝ) ^ 33 := by ring
            nlinarith only [h1, h2, show (0 : ℝ) ≤ (4 : ℝ) ^ 28 by positivity]
          have h1 : 512 * (4 : ℝ) ^ 28 * (z : ℝ) ^ 2 ≤ (4 : ℝ) ^ 33 * (z : ℝ) ^ 2 := by gcongr
          have h3 : 512 * (4 : ℝ) ^ 28 * (z : ℝ) ^ 2 ≤ (Real.log (H : ℝ)) ^ 12 := h1.trans hMajAbs
          nlinarith only [h3, pow_pos hHR 3]
  have h120 : 119 * ((H : ℝ) ^ 3) / ((z : ℝ) ^ 2) + ((H : ℝ) ^ 3) / ((z : ℝ) ^ 2) =
      120 * ((H : ℝ) ^ 3) / ((z : ℝ) ^ 2) := by ring
  linarith

theorem lemma62_fourth_moment {z : ℕ} (hz : 2 ≤ z) :
    ∃ H0 : ℕ, 16 ≤ H0 ∧ ∀ H : ℕ, H0 ≤ H →
      ∀ aI bI : ℕ, aI ≤ bI → bI ≤ H →
        (∫ α in (0 : ℝ)..1, ‖gHat z aI bI α‖ ^ 4) ≤ 121 * ((H : ℝ) ^ 3) / ((z : ℝ) ^ 2) := by
  obtain ⟨Hminor, _, hSI_minor⟩ := SI_minor_arc_bound
  obtain ⟨Menv, hMenv, hpref⟩ := GoldbachMajorArc.Polylog.uniform_prefix_error 14 26 (by norm_num)
  have hsav := GoldbachMajorArc.Polylog.envelope_saving 14 26 Menv
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog_top : Tendsto (fun H : ℕ => Real.log (H : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp ht
  have hev_sav := hsav.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hev_V : ∀ᶠ H : ℕ in atTop,
      100000 ≤ Real.log (H : ℝ) ∧
      (V z : ℝ) ≤ (Qpow H : ℝ) ∧
      (4 * Real.log (H : ℝ)) ^ 14 ≤ (H : ℝ) / 2 ∧
      (Qpow H : ℝ) * ((V z : ℝ) + 1) ^ 2 * (Real.log (H : ℝ)) ^ 12 ≤ (H : ℝ) ∧
      (36 * (z : ℝ) ^ 2) * (1 + (V z : ℝ) ^ 2) ≤ (Real.log (H : ℝ)) ^ 2 ∧
      (4 : ℝ) ^ 33 * (z : ℝ) ^ 2 ≤ (Real.log (H : ℝ)) ^ 12 := by
    have hpow1 := ((isLittleO_log_rpow_rpow_atTop (14 : ℝ) (by norm_num : (0 : ℝ) < 1)).comp_tendsto ht).bound
      (show (0 : ℝ) < 1 / (2 * (4 : ℝ) ^ 14) by positivity)
    have hpow2 := ((isLittleO_log_rpow_rpow_atTop (26 : ℝ) (by norm_num : (0 : ℝ) < 1)).comp_tendsto ht).bound
      (show (0 : ℝ) < 1 / ((4 : ℝ) ^ 14 * ((V z : ℝ) + 1) ^ 2) by positivity)
    have hLbig := hlog_top.eventually_ge_atTop (max 100000 (max (V z : ℝ)
      (max (36 * (z : ℝ) ^ 2 * (1 + (V z : ℝ) ^ 2)) ((4 : ℝ) ^ 33 * (z : ℝ) ^ 2))))
    filter_upwards [eventually_ge_atTop (1000 : ℕ), hpow1, hpow2, hLbig] with H hH1000 h1 h2 hL
    change max 100000 (max (V z : ℝ) (max (36 * (z : ℝ) ^ 2 * (1 + (V z : ℝ) ^ 2))
      ((4 : ℝ) ^ 33 * (z : ℝ) ^ 2))) ≤ Real.log (H : ℝ) at hL
    have hL100 : 100000 ≤ Real.log (H : ℝ) := (le_max_left _ _).trans hL
    have hLpos : 0 < Real.log (H : ℝ) := by linarith
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
    have hlog_le_dyadic : Real.log (H : ℝ) ≤ (Nat.log 2 (H + 2) : ℝ) := by
      let k := Nat.log 2 (H + 2)
      have hk : 3 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
      have hpow : H < 2 ^ (k + 1) := by
        have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (H + 2); dsimp [k]; omega
      have hl := Real.log_le_log hHpos (show (H : ℝ) ≤ (2 : ℝ) ^ (k + 1) by exact_mod_cast hpow.le)
      rw [Real.log_pow] at hl; push_cast at hl
      have hlog2 : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
      have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hstep : ((k : ℝ) + 1) * Real.log 2 ≤ ((k : ℝ) + 1) * (3 / 4) := by gcongr
      linarith
    have hQ_ge : (Real.log (H : ℝ)) ^ 14 ≤ (Qpow H : ℝ) := by
      unfold Qpow GoldbachMajorArc.Polylog.cutoff
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ hLpos.le hlog_le_dyadic 14
    have hQ_le : (Qpow H : ℝ) ≤ (4 * Real.log (H : ℝ)) ^ 14 :=
      GoldbachMajorArc.Polylog.cutoff_le_log 14 (by omega)
    refine ⟨hL100, ?_, ?_, ?_, ?_, ?_⟩
    · have hVle : (V z : ℝ) ≤ Real.log (H : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
      have hLle : Real.log (H : ℝ) ≤ (Real.log (H : ℝ)) ^ 14 := le_self_pow₀ (by linarith) (by omega)
      exact hVle.trans (hLle.trans hQ_ge)
    · change ‖(Real.log (H : ℝ)) ^ (14 : ℝ)‖ ≤ 1 / (2 * (4 : ℝ) ^ 14) * ‖(H : ℝ) ^ (1 : ℝ)‖ at h1
      rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hLpos.le 14), abs_of_nonneg hHpos.le] at h1
      rw [mul_pow]
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ 14)
      have hsimp : (4 : ℝ) ^ 14 * (1 / (2 * (4 : ℝ) ^ 14) * (H : ℝ)) = (H : ℝ) / 2 := by
        field_simp
      linarith
    · change ‖(Real.log (H : ℝ)) ^ (26 : ℝ)‖ ≤
        1 / ((4 : ℝ) ^ 14 * ((V z : ℝ) + 1) ^ 2) * ‖(H : ℝ) ^ (1 : ℝ)‖ at h2
      rw [show (26 : ℝ) = ((26 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hLpos.le 26), abs_of_nonneg hHpos.le] at h2
      calc
        (Qpow H : ℝ) * ((V z : ℝ) + 1) ^ 2 * (Real.log (H : ℝ)) ^ 12
          ≤ (4 * Real.log (H : ℝ)) ^ 14 * ((V z : ℝ) + 1) ^ 2 * (Real.log (H : ℝ)) ^ 12 := by gcongr
        _ = (4 : ℝ) ^ 14 * ((V z : ℝ) + 1) ^ 2 * (Real.log (H : ℝ)) ^ 26 := by rw [mul_pow]; ring
        _ ≤ (4 : ℝ) ^ 14 * ((V z : ℝ) + 1) ^ 2 *
              (1 / ((4 : ℝ) ^ 14 * ((V z : ℝ) + 1) ^ 2) * (H : ℝ)) := by gcongr
        _ = (H : ℝ) := by
            have hne : (4 : ℝ) ^ 14 * ((V z : ℝ) + 1) ^ 2 ≠ 0 := by positivity
            field_simp [hne]
    · have h1' : (36 * (z : ℝ) ^ 2) * (1 + (V z : ℝ) ^ 2) ≤ Real.log (H : ℝ) :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
      exact h1'.trans (le_self_pow₀ (by linarith) (by omega))
    · have h1' : (4 : ℝ) ^ 33 * (z : ℝ) ^ 2 ≤ Real.log (H : ℝ) :=
        (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
      exact h1'.trans (le_self_pow₀ (by linarith) (by omega))
  obtain ⟨H2, hH2⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (max Hminor 1000)).and (hpref.and (hev_sav.and hev_V)))
  refine ⟨max H2 16, le_max_right _ _, ?_⟩
  intro H hH aI bI hab hbH
  obtain ⟨hHmin, hprefH, hsavH, hL100, hVQ, hQhalf, hVerr, hMinAbs, hMajAbs⟩ := hH2 H ((le_max_left _ _).trans hH)
  have hH1000 : 1000 ≤ H := (le_max_right _ _).trans hHmin
  have hVQ_nat : V z ≤ Qpow H := by exact_mod_cast hVQ
  have hsplit := lemma62_split_integral z H aI bI
  have hmin := lemma62_minor_integral hz hH1000 hbH hVQ_nat hMinAbs
    (hSI_minor H ((le_max_left _ _).trans hHmin) aI bI hab hbH)
  have hmaj : (∑ q ∈ Finset.Icc 1 (Qpow H),
      ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
        ∫ α in Set.Icc (0 : ℝ) 1,
          Set.indicator (majorArc H q a) (fun α => ‖gHat z aI bI α‖ ^ 4) α) ≤
      120 * ((H : ℝ) ^ 3) / ((z : ℝ) ^ 2) := by
    refine (Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun a ha => ?_).trans
      (lemma62_major_sum_bound hz hH1000 hL100 hMajAbs)
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    have hcop := (Finset.mem_filter.mp ha).2
    exact lemma62_major_arc_bound hMenv hH1000 hab hbH hq1 hqQ hcop (hprefH q a hq1 hqQ)
      hsavH hL100 hQhalf hVerr
  have h121 : 120 * ((H : ℝ) ^ 3) / ((z : ℝ) ^ 2) + ((H : ℝ) ^ 3) / ((z : ℝ) ^ 2) =
      121 * ((H : ℝ) ^ 3) / ((z : ℝ) ^ 2) := by ring
  linarith

/-! ### Proposition 3AD(i): Mean square and uniform all-interval bound -/

theorem mean_square_bound {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C_ms : ℝ, 0 < C_ms ∧ ∀ z : ℕ, 2 ≤ z →
      ∃ M0 : ℝ, 16 ≤ M0 ∧ ∀ M : ℝ, M0 ≤ M →
        let h := M ^ θ
        let H := Nat.floor h
        ∀ a b : ℕ, a ≤ b → b ≤ H →
          (∑ n ∈ Finset.Icc (Nat.ceil M) (Nat.floor (M + h)),
            (Rminus n a b - PVminus z n a b) ^ 2) ≤ C_ms * h ^ 3 / (z : ℝ) := by
  obtain ⟨C_W, hCWpos, M_W, hMW16, hSW⟩ := SW_fourth_moment hθ0 hθ1
  let C_ms : ℝ := Real.sqrt (121 * C_W) + 1
  refine ⟨C_ms, by positivity, ?_⟩
  intro z hz
  obtain ⟨H0, hH016, hL62⟩ := lemma62_fourth_moment hz
  have hh_top : Tendsto (fun M : ℝ => M ^ θ) atTop atTop := tendsto_rpow_atTop hθ0
  have hrat : Tendsto (fun M : ℝ => M ^ θ / M) atTop (nhds 0) := by
    have ht := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 - θ by linarith)
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    rw [show -(1 - θ) = θ - 1 by ring, Real.rpow_sub hM, Real.rpow_one]
  have hev1 := hh_top.eventually_ge_atTop ((H0 : ℝ) + 2)
  have hev2 := hrat.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num))
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp (hev1.and hev2)
  refine ⟨max M_W (max M1 16), le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro M hM h H a b hab hbH
  have hMMW : M_W ≤ M := (le_max_left _ _).trans hM
  obtain ⟨hhH0, hratM⟩ := hM1 M (((le_max_left _ _).trans (le_max_right _ _)).trans hM)
  have hM16 : 16 ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hMpos : 0 < M := by linarith
  have hhpos : 0 < h := by linarith
  have hHge : H0 ≤ H := Nat.le_floor (by linarith)
  have hhM : h ≤ M / 10 := by
    have : h / M < 1 / 10 := hratM
    rw [div_lt_div_iff₀ hMpos (by norm_num)] at this
    linarith
  let aW := Nat.floor M - H
  let LW := 2 * H + 2
  let W := WFin M h
  have hW_eq : W = Finset.Ico aW (aW + LW) := rfl
  let gFun : ℕ → ℝ := fun t => if t ∈ Finset.Ioc a b then w t - betaV z t else 0
  let wW : ℕ → ℝ := fun m => if m ∈ W then w m else 0
  let cConv : ℕ → ℝ := fun n => ∑ t ∈ Finset.Ioc a b, gFun t * wW (n - t)
  have hconv_eq : ∀ n ∈ Finset.Icc (Nat.ceil M) (Nat.floor (M + h)),
      Rminus n a b - PVminus z n a b = cConv n := by
    intro n hn
    obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hn
    unfold Rminus PVminus
    dsimp [cConv]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htI := Finset.mem_Ioc.mp ht
    have htH : t ≤ H := htI.2.trans hbH
    have hflM_le : Nat.floor M ≤ n := (Nat.floor_le_ceil M).trans hnlo
    have hnhi_le : n ≤ Nat.floor M + H + 1 := by
      have h1 : (n : ℝ) ≤ M + h := (show (n : ℝ) ≤ (Nat.floor (M + h) : ℝ) by exact_mod_cast hnhi).trans
        (Nat.floor_le (by linarith))
      have h2 : M < (Nat.floor M : ℝ) + 1 := Nat.lt_floor_add_one M
      have h3 : h < (H : ℝ) + 1 := Nat.lt_floor_add_one h
      have h4 : (n : ℝ) < (Nat.floor M : ℝ) + (H : ℝ) + 2 := by linarith
      have h5 : n < Nat.floor M + H + 2 := by exact_mod_cast h4
      omega
    have hH_le_M : H ≤ Nat.floor M := by
      have : (H : ℝ) ≤ (Nat.floor M : ℝ) := by
        have h1 : (H : ℝ) ≤ h := Nat.floor_le hhpos.le
        have h2 : M - 1 < (Nat.floor M : ℝ) := by linarith [Nat.lt_floor_add_one M]
        linarith
      exact_mod_cast this
    have hnt_mem : n - t ∈ W := by
      rw [hW_eq, Finset.mem_Ico]
      dsimp [aW, LW]
      omega
    dsimp [gFun, wW]
    rw [ite_eq_left ht, ite_eq_left hnt_mem]
    ring
  let Nfin := Finset.Icc aW (aW + LW + H)
  have hprod_eq : ∀ α : ℝ, gHat z a b α * SW M h α =
      ∑ n ∈ Nfin, (cConv n : ℂ) * ePhase ((n : ℝ) * α) := by
    intro α
    have hg : gHat z a b α = ∑ t ∈ Finset.Ioc a b, (gFun t : ℂ) * ePhase ((t : ℝ) * α) := by
      unfold gHat SI BI
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      dsimp [gFun]; rw [ite_eq_left ht]; push_cast; ring
    rw [hg]
    unfold SW
    rw [Finset.sum_mul]
    calc
      ∑ t ∈ Finset.Ioc a b, (gFun t : ℂ) * ePhase ((t : ℝ) * α) *
          ∑ m ∈ W, (w m : ℂ) * ePhase ((m : ℝ) * α)
        = ∑ t ∈ Finset.Ioc a b, ∑ m ∈ W,
            ((gFun t * w m : ℝ) : ℂ) * ePhase (((t + m : ℕ) : ℝ) * α) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          push_cast
          rw [add_mul, ePhase_add]
          ring
      _ = ∑ t ∈ Finset.Ioc a b, ∑ m ∈ W, ∑ n ∈ Nfin,
            if t + m = n then ((gFun t * w m : ℝ) : ℂ) * ePhase ((n : ℝ) * α) else 0 := by
          refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun m hm => ?_
          have htI := Finset.mem_Ioc.mp ht
          have hmI := Finset.mem_Ico.mp hm
          have hmem : t + m ∈ Nfin := by
            dsimp [Nfin]; rw [Finset.mem_Icc]
            have : t ≤ H := htI.2.trans hbH
            omega
          simp [hmem]
      _ = ∑ n ∈ Nfin, (cConv n : ℂ) * ePhase ((n : ℝ) * α) := by
          have hswap : ∀ t ∈ Finset.Ioc a b,
              (∑ m ∈ W, ∑ n ∈ Nfin, if t + m = n then ((gFun t * w m : ℝ) : ℂ) * ePhase ((n : ℝ) * α) else 0) =
              ∑ n ∈ Nfin, ∑ m ∈ W, if t + m = n then ((gFun t * w m : ℝ) : ℂ) * ePhase ((n : ℝ) * α) else 0 :=
            fun _ _ => Finset.sum_comm
          rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          dsimp [cConv]
          rw [Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases hle : t ≤ n
          · by_cases hm : n - t ∈ W
            · have huniq : (∑ m ∈ W, if t + m = n then ((gFun t * w m : ℝ) : ℂ) * ePhase ((n : ℝ) * α) else 0) =
                  ((gFun t * w (n - t) : ℝ) : ℂ) * ePhase ((n : ℝ) * α) := by
                have hcond : ∀ m ∈ W,
                    (if t + m = n then ((gFun t * w m : ℝ) : ℂ) * ePhase ((n : ℝ) * α) else 0) =
                    if m = n - t then ((gFun t * w m : ℝ) : ℂ) * ePhase ((n : ℝ) * α) else 0 := by
                  intro m _
                  by_cases he : m = n - t
                  · subst he; simp [Nat.add_sub_of_le hle]
                  · have hne : t + m ≠ n := by omega
                    simp [he, hne]
                rw [Finset.sum_congr rfl hcond]
                simp [hm]
              rw [huniq]
              dsimp [wW]; rw [ite_eq_left hm]
            · have hzero : ∀ m ∈ W,
                  (if t + m = n then ((gFun t * w m : ℝ) : ℂ) * ePhase ((n : ℝ) * α) else 0) = 0 := by
                intro m hmW
                split_ifs with he
                · exfalso; apply hm
                  have : m = n - t := by omega
                  rwa [← this]
                · rfl
              rw [Finset.sum_eq_zero hzero]
              dsimp [wW]; rw [ite_eq_right hm]; simp
          · have hzero : ∀ m ∈ W,
                (if t + m = n then ((gFun t * w m : ℝ) : ℂ) * ePhase ((n : ℝ) * α) else 0) = 0 := by
              intro m _
              split_ifs with he
              · omega
              · rfl
            rw [Finset.sum_eq_zero hzero]
            have h0 : n - t = 0 := Nat.sub_eq_zero_of_le (by omega)
            have h0not : 0 ∉ W := by
              rw [hW_eq, Finset.mem_Ico]
              have hH_le_M : H + 1 ≤ Nat.floor M := by
                have h1 : (H : ℝ) ≤ h := Nat.floor_le hhpos.le
                have h2 : M - 1 < (Nat.floor M : ℝ) := by linarith [Nat.lt_floor_add_one M]
                have : (H : ℝ) + 1 < (Nat.floor M : ℝ) := by linarith
                exact_mod_cast this.le
              dsimp [aW]; omega
            dsimp [wW]; rw [h0, ite_eq_right h0not]; simp
  have hsubN : Finset.Icc (Nat.ceil M) (Nat.floor (M + h)) ⊆ Nfin := by
    intro n hn
    obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hn
    have hflM_le : Nat.floor M ≤ n := (Nat.floor_le_ceil M).trans hnlo
    have hnhi_le : n ≤ Nat.floor M + H + 1 := by
      have h1 : (n : ℝ) ≤ M + h := (show (n : ℝ) ≤ (Nat.floor (M + h) : ℝ) by exact_mod_cast hnhi).trans
        (Nat.floor_le (by linarith))
      have h2 : M < (Nat.floor M : ℝ) + 1 := Nat.lt_floor_add_one M
      have h3 : h < (H : ℝ) + 1 := Nat.lt_floor_add_one h
      have h4 : (n : ℝ) < (Nat.floor M : ℝ) + (H : ℝ) + 2 := by linarith
      have h5 : n < Nat.floor M + H + 2 := by exact_mod_cast h4
      omega
    have hH_le_M : H ≤ Nat.floor M := by
      have h1 : (H : ℝ) ≤ h := Nat.floor_le hhpos.le
      have h2 : M - 1 < (Nat.floor M : ℝ) := by linarith [Nat.lt_floor_add_one M]
      exact_mod_cast (show (H : ℝ) ≤ (Nat.floor M : ℝ) by linarith)
    dsimp [Nfin, aW, LW]
    rw [Finset.mem_Icc]
    omega
  have hsum_le_int : (∑ n ∈ Finset.Icc (Nat.ceil M) (Nat.floor (M + h)),
      (Rminus n a b - PVminus z n a b) ^ 2) ≤
      ∫ α in (0 : ℝ)..1, ‖gHat z a b α‖ ^ 2 * ‖SW M h α‖ ^ 2 := by
    calc
      ∑ n ∈ Finset.Icc (Nat.ceil M) (Nat.floor (M + h)), (Rminus n a b - PVminus z n a b) ^ 2
        = ∑ n ∈ Finset.Icc (Nat.ceil M) (Nat.floor (M + h)), (cConv n) ^ 2 :=
          Finset.sum_congr rfl fun n hn => by rw [hconv_eq n hn]
      _ ≤ ∑ n ∈ Nfin, (cConv n) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubN (fun _ _ _ => sq_nonneg _)
      _ = ∑ n ∈ Nfin, ‖(cConv n : ℂ)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ = ∫ α in (0 : ℝ)..1, ‖∑ n ∈ Nfin, (cConv n : ℂ) * ePhase ((n : ℝ) * α)‖ ^ 2 :=
          (parseval_finset_nat Nfin (fun n => (cConv n : ℂ))).symm
      _ = ∫ α in (0 : ℝ)..1, ‖gHat z a b α‖ ^ 2 * ‖SW M h α‖ ^ 2 := by
          refine intervalIntegral.integral_congr fun α _ => ?_
          rw [← hprod_eq α, norm_mul, mul_pow]
  have hSW_cont : Continuous (fun α : ℝ => ‖SW M h α‖ ^ 2) :=
    (continuous_finsetSum (WFin M h) fun m _ =>
      continuous_const.mul (continuous_ePhase_mul (m : ℝ))).norm.pow 2
  have hCS := integral_mul_sq_le_continuous
    ((continuous_gHat z a b).norm.pow 2) hSW_cont
  have hG4 : (∫ α in (0 : ℝ)..1, (‖gHat z a b α‖ ^ 2) ^ 2) ≤ 121 * h ^ 3 / ((z : ℝ) ^ 2) := by
    have h4 : ∀ α, (‖gHat z a b α‖ ^ 2) ^ 2 = ‖gHat z a b α‖ ^ 4 := fun _ => by ring
    simp_rw [h4]
    refine (hL62 H hHge a b hab hbH).trans ?_
    have hHh : (H : ℝ) ≤ h := Nat.floor_le hhpos.le
    gcongr
  have hW4 : (∫ α in (0 : ℝ)..1, (‖SW M h α‖ ^ 2) ^ 2) ≤ C_W * h ^ 3 := by
    have h4 : ∀ α, (‖SW M h α‖ ^ 2) ^ 2 = ‖SW M h α‖ ^ 4 := fun _ => by ring
    simp_rw [h4]
    exact hSW M hMMW
  have hInt_nonneg : 0 ≤ ∫ α in (0 : ℝ)..1, ‖gHat z a b α‖ ^ 2 * ‖SW M h α‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => by positivity)
  have hInt_sq : (∫ α in (0 : ℝ)..1, ‖gHat z a b α‖ ^ 2 * ‖SW M h α‖ ^ 2) ^ 2 ≤
      (C_ms * h ^ 3 / (z : ℝ)) ^ 2 := by
    refine hCS.trans ?_
    have hmul := mul_le_mul hG4 hW4
      (intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)) (by positivity)
    refine hmul.trans ?_
    have hzpos : (0 : ℝ) < (z : ℝ) := by positivity
    have hsq : Real.sqrt (121 * C_W) ^ 2 = 121 * C_W := Real.sq_sqrt (by positivity)
    have hC_ge : 121 * C_W ≤ C_ms ^ 2 := by
      dsimp [C_ms]
      nlinarith [Real.sqrt_nonneg (121 * C_W)]
    calc
      121 * h ^ 3 / (z : ℝ) ^ 2 * (C_W * h ^ 3)
        = (121 * C_W) * (h ^ 3 / (z : ℝ)) ^ 2 := by ring
      _ ≤ C_ms ^ 2 * (h ^ 3 / (z : ℝ)) ^ 2 := by gcongr
      _ = (C_ms * h ^ 3 / (z : ℝ)) ^ 2 := by ring
  have hInt_le : (∫ α in (0 : ℝ)..1, ‖gHat z a b α‖ ^ 2 * ‖SW M h α‖ ^ 2) ≤ C_ms * h ^ 3 / (z : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ C_ms * h ^ 3 / (z : ℝ) by positivity]
  exact hsum_le_int.trans hInt_le

set_option maxHeartbeats 400000 in
open Classical in
theorem prop3AD_all_intervals {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C_AD : ℝ, 0 < C_AD ∧ ∀ z : ℕ, 8 ≤ z →
      ∃ M0 : ℝ, 16 ≤ M0 ∧ ∀ M : ℝ, M0 ≤ M →
        let h := M ^ θ
        let H := Nat.floor h
        (((Finset.Icc (Nat.ceil M) (Nat.floor (M + h))).filter (fun n =>
          ∃ a b : ℕ, a ≤ b ∧ b ≤ H ∧
            |Rminus n a b - PVminus z n a b| > C_AD * h * (z : ℝ) ^ (-(1 / 5 : ℝ)))).card : ℝ) ≤
          C_AD * h * (z : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C_ms, hCms_pos, hMS⟩ := mean_square_bound hθ0 hθ1
  obtain ⟨M_long, _, hLong⟩ := sum_w_Ico_le_of_long hθ0 hθ1
  let C_AD : ℝ := max (3 * C_ms + 1) (2 + 2 * (Real.exp 162 * (400 / θ) * 2))
  refine ⟨C_AD, by positivity, ?_⟩
  intro z hz
  obtain ⟨M_ms, _, hMSz⟩ := hMS z (by omega)
  let K : ℕ := Nat.ceil ((z : ℝ) ^ (1 / 4 : ℝ))
  have hzR : (8 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hzpos : (0 : ℝ) < (z : ℝ) := by linarith
  have hKpos : 1 ≤ K := by
    dsimp [K]
    have h1 : (1 : ℝ) ≤ (z : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    exact_mod_cast (h1.trans (Nat.le_ceil _))
  have hKR_ge : (z : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
  have hKR_le : (K : ℝ) ≤ 2 * (z : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (z : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : (K : ℝ) < (z : ℝ) ^ (1 / 4 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hh_half : Tendsto (fun M : ℝ => M ^ (θ / 2)) atTop atTop := tendsto_rpow_atTop (by linarith)
  have hev1 := hh_half.eventually_ge_atTop (4 * (K : ℝ) + 16)
  have hrat : Tendsto (fun M : ℝ => M ^ θ / M) atTop (nhds 0) := by
    have ht := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 - θ by linarith)
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    rw [show -(1 - θ) = θ - 1 by ring, Real.rpow_sub hM, Real.rpow_one]
  have hev2 := hrat.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num))
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp (hev1.and hev2)
  refine ⟨max M_ms (max M_long (max M1 16)),
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
  intro M hM h H
  have hMms : M_ms ≤ M := (le_max_left _ _).trans hM
  have hMlong : M_long ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  obtain ⟨hMhalf, hratM⟩ := hM1 M (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hM)
  have hM16 : 16 ≤ M := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hM
  have hMpos : 0 < M := by linarith
  have hh_sq : M ^ (θ / 2) * M ^ (θ / 2) = h := by
    dsimp [h]; rw [← Real.rpow_add hMpos]; ring_nf
  have hhpos : 0 < h := by linarith [Real.rpow_pos_of_pos hMpos θ]
  have hHge : 2 * K ≤ H := by
    have hK4 : 4 * (K : ℝ) + 16 ≤ h := by
      have h1 : (1 : ℝ) ≤ M ^ (θ / 2) := by linarith [Nat.cast_nonneg (α := ℝ) K]
      nlinarith
    have : (2 * K : ℝ) ≤ h - 1 := by linarith
    have hfl : h - 1 < (H : ℝ) := by linarith [Nat.lt_floor_add_one h]
    exact_mod_cast (by push_cast; linarith : ((2 * K : ℕ) : ℝ) ≤ (H : ℝ))
  let endpt : ℕ → ℕ := fun k => k * H / K
  have hendpt_0 : endpt 0 = 0 := by simp [endpt]
  have hendpt_K : endpt K = H := by
    dsimp [endpt]
    exact Nat.mul_div_cancel_left H hKpos
  have hendpt_le : ∀ k ∈ Finset.range (K + 1), endpt k ≤ H := by
    intro k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp [endpt]
    exact (Nat.div_le_iff_le_mul_add_pred hKpos).mpr (by
      have : k * H ≤ K * H := Nat.mul_le_mul_right H hkK
      omega)
  have hendpt_mono : ∀ k1 k2 : ℕ, k1 ≤ k2 → endpt k1 ≤ endpt k2 := fun k1 k2 h12 =>
    Nat.div_le_div_right (Nat.mul_le_mul_right H h12)
  let Iall := Finset.Icc (Nat.ceil M) (Nat.floor (M + h))
  let badGrid (k : ℕ) : Finset ℕ :=
    Iall.filter (fun n => |Rminus n 0 (endpt k) - PVminus z n 0 (endpt k)| > h * (z : ℝ) ^ (-(1 / 4 : ℝ)))
  have hbadGrid_card : ∀ k ∈ Finset.range (K + 1),
      ((badGrid k).card : ℝ) ≤ C_ms * h * (z : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro k hk
    let thresh : ℝ := h * (z : ℝ) ^ (-(1 / 4 : ℝ))
    have htpos : 0 < thresh := by positivity
    have hmarkov : ((badGrid k).card : ℝ) * thresh ^ 2 ≤ C_ms * h ^ 3 / (z : ℝ) := by
      calc
        ((badGrid k).card : ℝ) * thresh ^ 2
          = ∑ _n ∈ badGrid k, thresh ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ badGrid k, (Rminus n 0 (endpt k) - PVminus z n 0 (endpt k)) ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hgt : thresh < |Rminus n 0 (endpt k) - PVminus z n 0 (endpt k)| :=
              (Finset.mem_filter.mp hn).2
            rw [← sq_abs (Rminus n 0 (endpt k) - PVminus z n 0 (endpt k))]
            exact pow_le_pow_left₀ htpos.le hgt.le 2
        _ ≤ ∑ n ∈ Iall, (Rminus n 0 (endpt k) - PVminus z n 0 (endpt k)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
        _ ≤ C_ms * h ^ 3 / (z : ℝ) := hMSz M hMms 0 (endpt k) (Nat.zero_le _) (hendpt_le k hk)
    have htsq : thresh ^ 2 = h ^ 2 * (z : ℝ) ^ (-(1 / 2 : ℝ)) := by
      dsimp [thresh]
      rw [mul_pow, ← Real.rpow_natCast ((z : ℝ) ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul hzpos.le]
      norm_num
    have hdiv_eq : (C_ms * h ^ 3 / (z : ℝ)) / thresh ^ 2 = C_ms * h * (z : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hzpow : (z : ℝ) * (z : ℝ) ^ (-(1 / 2 : ℝ)) = (z : ℝ) ^ (1 / 2 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (z : ℝ)]
        rw [← Real.rpow_add hzpos]
        norm_num
      have hinv : (z : ℝ) ^ (-(1 / 2 : ℝ)) = ((z : ℝ) ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hzpos.le (1 / 2)
      rw [htsq, div_div,
        show (z : ℝ) * (h ^ 2 * (z : ℝ) ^ (-(1 / 2 : ℝ))) = h ^ 2 * ((z : ℝ) * (z : ℝ) ^ (-(1 / 2 : ℝ))) by ring,
        hzpow, hinv]
      field_simp [hhpos.ne', (Real.rpow_pos_of_pos hzpos (1 / 2)).ne']
    have h1 := (le_div_iff₀ (sq_pos_of_pos htpos)).mpr hmarkov
    linarith
  let Bad := (Finset.range (K + 1)).biUnion badGrid
  have hBad_card : (Bad.card : ℝ) ≤ C_AD * h * (z : ℝ) ^ (-(1 / 4 : ℝ)) := by
    calc
      (Bad.card : ℝ) ≤ ∑ k ∈ Finset.range (K + 1), ((badGrid k).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Finset.range (K + 1), (C_ms * h * (z : ℝ) ^ (-(1 / 2 : ℝ))) :=
          Finset.sum_le_sum hbadGrid_card
      _ = ((K + 1 : ℕ) : ℝ) * (C_ms * h * (z : ℝ) ^ (-(1 / 2 : ℝ))) := by simp
      _ ≤ (3 * (z : ℝ) ^ (1 / 4 : ℝ)) * (C_ms * h * (z : ℝ) ^ (-(1 / 2 : ℝ))) := by
          have h1 : (1 : ℝ) ≤ (z : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
          have hK1 : ((K + 1 : ℕ) : ℝ) ≤ 3 * (z : ℝ) ^ (1 / 4 : ℝ) := by push_cast; linarith
          gcongr
      _ = (3 * C_ms) * h * (z : ℝ) ^ (-(1 / 4 : ℝ)) := by
          have hpow : (z : ℝ) ^ (1 / 4 : ℝ) * (z : ℝ) ^ (-(1 / 2 : ℝ)) = (z : ℝ) ^ (-(1 / 4 : ℝ)) := by
            rw [← Real.rpow_add hzpos]; norm_num
          calc
            3 * (z : ℝ) ^ (1 / 4 : ℝ) * (C_ms * h * (z : ℝ) ^ (-(1 / 2 : ℝ)))
              = 3 * C_ms * h * ((z : ℝ) ^ (1 / 4 : ℝ) * (z : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
            _ = _ := by rw [hpow]
      _ ≤ C_AD * h * (z : ℝ) ^ (-(1 / 4 : ℝ)) := by
          have hCA : 3 * C_ms ≤ C_AD := by
            have := le_max_left (3 * C_ms + 1) (2 + 2 * (Real.exp 162 * (400 / θ) * 2))
            linarith
          gcongr
  have hgood_bound : ∀ n ∈ Iall, n ∉ Bad →
      ∀ a b : ℕ, a ≤ b → b ≤ H →
        |Rminus n a b - PVminus z n a b| ≤ C_AD * h * (z : ℝ) ^ (-(1 / 5 : ℝ)) := by
    intro n hn hnot a b hab hbH
    have hgrid_ok : ∀ k ∈ Finset.range (K + 1),
        |Rminus n 0 (endpt k) - PVminus z n 0 (endpt k)| ≤ h * (z : ℝ) ^ (-(1 / 4 : ℝ)) := by
      intro k hk
      by_contra hgt
      push Not at hgt
      apply hnot
      exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hn, hgt⟩⟩
    have hslice : ∀ k : ℕ, k < K →
        PVminus z n (endpt k) (endpt (k + 1)) ≤
          Real.exp 162 * (400 / θ) * 2 * h * (z : ℝ) ^ (-(1 / 5 : ℝ)) := by
      intro k hk
      let lo := endpt k
      let hi := endpt (k + 1)
      have hlohi : lo ≤ hi := hendpt_mono k (k + 1) (Nat.le_succ k)
      have hhiH : hi ≤ H := hendpt_le (k + 1) (Finset.mem_range.mpr (by omega))
      have hlen_hi : hi - lo ≤ H / K + 1 := by
        dsimp [lo, hi, endpt]
        have h1 : (k + 1) * H = k * H + H := by ring
        have h2 : (k * H + H) / K ≤ k * H / K + H / K + 1 := by
          have := Nat.div_add_mod (k * H) K
          have := Nat.div_add_mod H K
          have := Nat.mod_lt (k * H) hKpos
          have := Nat.mod_lt H hKpos
          have hbound : k * H + H < (k * H / K + H / K + 2) * K := by nlinarith
          have hlt := (Nat.div_lt_iff_lt_mul hKpos).mpr hbound
          omega
        rw [h1]
        exact Nat.sub_le_iff_le_add.mpr (h2.trans (le_of_eq (by ring)))
      let len := max (hi - lo) (Nat.ceil (M ^ (θ / 2)))
      have hlen_ge : M ^ (θ / 2) ≤ (len : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
      have hlen_le : (len : ℝ) ≤ 2 * h / (K : ℝ) := by
        have h1 : ((hi - lo : ℕ) : ℝ) ≤ 2 * h / (K : ℝ) := by
          have hHK : ((H / K : ℕ) : ℝ) ≤ h / (K : ℝ) := by
            exact (Nat.cast_div_le).trans (div_le_div_of_nonneg_right (Nat.floor_le hhpos.le) (by positivity))
          have h1le : (1 : ℝ) ≤ h / (K : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            have hK4 : 4 * (K : ℝ) + 16 ≤ h := by
              have h1 : (1 : ℝ) ≤ M ^ (θ / 2) := by linarith [Nat.cast_nonneg (α := ℝ) K]
              nlinarith
            linarith
          have hcast : ((hi - lo : ℕ) : ℝ) ≤ ((H / K : ℕ) : ℝ) + 1 := by exact_mod_cast hlen_hi
          have h2h : h / (K : ℝ) + h / (K : ℝ) = 2 * h / (K : ℝ) := by ring
          linarith
        have h2 : ((Nat.ceil (M ^ (θ / 2)) : ℕ) : ℝ) ≤ 2 * h / (K : ℝ) := by
          have hcl : ((Nat.ceil (M ^ (θ / 2)) : ℕ) : ℝ) ≤ M ^ (θ / 2) + 1 :=
            (Nat.ceil_lt_add_one (by positivity)).le
          have hM1' : 2 * (K : ℝ) * (M ^ (θ / 2) + 1) ≤ 2 * h := by
            have hstep : 4 * (K : ℝ) ≤ M ^ (θ / 2) := by linarith
            have hm1 : 1 ≤ M ^ (θ / 2) := by linarith [Nat.cast_nonneg (α := ℝ) K]
            nlinarith
          rw [le_div_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_right hcl (Nat.cast_nonneg (α := ℝ) K)
          nlinarith only [hmul, hM1', Nat.cast_nonneg (α := ℝ) K, Real.rpow_nonneg hMpos.le (θ / 2)]
        dsimp [len]
        rcases le_total (hi - lo) (Nat.ceil (M ^ (θ / 2))) with hle | hle
        · rw [max_eq_right hle]; exact h2
        · rw [max_eq_left hle]; exact h1
      have hnlo := (Finset.mem_Icc.mp hn).1
      have hnhi := (Finset.mem_Icc.mp hn).2
      have hH_le_n : H ≤ n := by
        have h1 : (H : ℝ) ≤ M / 10 := by
          have : h / M < 1 / 10 := hratM
          have hhM : h ≤ M / 10 := by rw [div_lt_div_iff₀ hMpos (by norm_num)] at this; linarith
          exact (Nat.floor_le hhpos.le).trans hhM
        have h2 : M ≤ (n : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast hnlo)
        exact_mod_cast (by linarith : (H : ℝ) ≤ (n : ℝ))
      have ha_add : ((n - hi + len : ℕ) : ℝ) ≤ 3 * M := by
        have hnM : (n : ℝ) ≤ M + h := (show (n : ℝ) ≤ (Nat.floor (M + h) : ℝ) by exact_mod_cast hnhi).trans
          (Nat.floor_le (by linarith))
        have hhM : h ≤ M / 10 := by
          have : h / M < 1 / 10 := hratM
          rw [div_lt_div_iff₀ hMpos (by norm_num)] at this; linarith
        have hlen2h : (len : ℝ) ≤ 2 * h := hlen_le.trans (div_le_self (by positivity) (by exact_mod_cast hKpos))
        have hsub : ((n - hi : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n hi
        push_cast
        linarith
      have hPV_le_sum : PVminus z n lo hi ≤
          ((V z : ℝ) / ((V z).totient : ℝ)) * ∑ m ∈ Finset.Ico (n - hi) (n - hi + len), w m := by
        unfold PVminus
        calc
          ∑ t ∈ Finset.Ioc lo hi, betaV z t * w (n - t)
            ≤ ∑ t ∈ Finset.Ioc lo hi, ((V z : ℝ) / ((V z).totient : ℝ)) * w (n - t) := by
              refine Finset.sum_le_sum fun t _ =>
                mul_le_mul_of_nonneg_right (betaV_le_ratio z t) (w_nonneg _)
          _ = ((V z : ℝ) / ((V z).totient : ℝ)) * ∑ t ∈ Finset.Ioc lo hi, w (n - t) :=
              (Finset.mul_sum ..).symm
          _ = ((V z : ℝ) / ((V z).totient : ℝ)) *
                ∑ m ∈ (Finset.Ioc lo hi).image (fun t => n - t), w m := by
              congr 1
              symm
              refine Finset.sum_image fun t1 ht1 t2 ht2 h => ?_
              have h1 : t1 ≤ n := ((Finset.mem_Ioc.mp ht1).2.trans hhiH).trans hH_le_n
              have h2 : t2 ≤ n := ((Finset.mem_Ioc.mp ht2).2.trans hhiH).trans hH_le_n
              omega
          _ ≤ ((V z : ℝ) / ((V z).totient : ℝ)) * ∑ m ∈ Finset.Ico (n - hi) (n - hi + len), w m := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => w_nonneg _)
              intro m hm
              obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
              obtain ⟨htlo, hthi⟩ := Finset.mem_Ioc.mp ht
              have htn : t ≤ n := (hthi.trans hhiH).trans hH_le_n
              have hhin : hi ≤ n := hhiH.trans hH_le_n
              have hlen_ge_diff : hi - lo ≤ len := le_max_left _ _
              rw [Finset.mem_Ico]
              omega
      calc
        PVminus z n lo hi
          ≤ ((V z : ℝ) / ((V z).totient : ℝ)) * ((400 / θ) * (len : ℝ)) :=
            hPV_le_sum.trans (mul_le_mul_of_nonneg_left (hLong M hMlong (n - hi) len hlen_ge ha_add) (by positivity))
        _ ≤ (Real.exp 162 * (z : ℝ) ^ (1 / 20 : ℝ)) * ((400 / θ) * (2 * h / (K : ℝ))) := by
            gcongr
            exact wheel_ratio_le (by omega)
        _ ≤ (Real.exp 162 * (z : ℝ) ^ (1 / 20 : ℝ)) * ((400 / θ) * (2 * h / ((z : ℝ) ^ (1 / 4 : ℝ)))) := by
            gcongr
        _ = Real.exp 162 * (400 / θ) * 2 * h * (z : ℝ) ^ (-(1 / 5 : ℝ)) := by
            have hpow : (z : ℝ) ^ (1 / 20 : ℝ) / (z : ℝ) ^ (1 / 4 : ℝ) = (z : ℝ) ^ (-(1 / 5 : ℝ)) := by
              rw [← Real.rpow_sub hzpos]; norm_num
            calc
              Real.exp 162 * (z : ℝ) ^ (1 / 20 : ℝ) * (400 / θ * (2 * h / (z : ℝ) ^ (1 / 4 : ℝ)))
                = Real.exp 162 * (400 / θ) * 2 * h * ((z : ℝ) ^ (1 / 20 : ℝ) / (z : ℝ) ^ (1 / 4 : ℝ)) := by ring
              _ = _ := by rw [hpow]
    have hpref_bound : ∀ c : ℕ, c ≤ H →
        |Rminus n 0 c - PVminus z n 0 c| ≤
          h * (z : ℝ) ^ (-(1 / 4 : ℝ)) +
            Real.exp 162 * (400 / θ) * 2 * h * (z : ℝ) ^ (-(1 / 5 : ℝ)) := by
      intro c hcH
      by_cases hcH_eq : c = H
      · subst hcH_eq
        rw [← hendpt_K]
        have h1 := hgrid_ok K (Finset.mem_range.mpr (Nat.lt_succ_self K))
        have hnn : 0 ≤ Real.exp 162 * (400 / θ) * 2 * h * (z : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
        linarith
      · have hexk : ∃ k : ℕ, k < K ∧ endpt k ≤ c ∧ c ≤ endpt (k + 1) := by
          let S := (Finset.range (K + 1)).filter (fun k => endpt k ≤ c)
          have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [hendpt_0]⟩
          let k := S.max' ⟨0, h0S⟩
          have hkS : k ∈ S := Finset.max'_mem S ⟨0, h0S⟩
          obtain ⟨hkR, hkc⟩ := Finset.mem_filter.mp hkS
          have hkK : k < K := by
            have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkR)
            by_contra hge
            have hkeq : k = K := by omega
            rw [hkeq, hendpt_K] at hkc
            omega
          have hnext : c < endpt (k + 1) := by
            by_contra hle
            push Not at hle
            have hmem : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
            have hle_max := Finset.le_max' S (k + 1) hmem
            omega
          exact ⟨k, hkK, hkc, hnext.le⟩
        obtain ⟨k, hkK, hlo, hhi⟩ := hexk
        have hR_mono : Rminus n 0 (endpt k) ≤ Rminus n 0 c ∧ Rminus n 0 c ≤ Rminus n 0 (endpt (k + 1)) := by
          constructor <;>
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right (by assumption))
              (fun _ _ _ => mul_nonneg (w_nonneg _) (w_nonneg _))
        have hP_mono : PVminus z n 0 (endpt k) ≤ PVminus z n 0 c ∧
            PVminus z n 0 c ≤ PVminus z n 0 (endpt (k + 1)) := by
          constructor <;>
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right (by assumption))
              (fun _ _ _ => mul_nonneg (betaV_nonneg _ _) (w_nonneg _))
        have hP_diff : PVminus z n 0 (endpt (k + 1)) - PVminus z n 0 (endpt k) =
            PVminus z n (endpt k) (endpt (k + 1)) := by
          unfold PVminus
          have hsplit : Finset.Ioc 0 (endpt (k + 1)) =
              Finset.Ioc 0 (endpt k) ∪ Finset.Ioc (endpt k) (endpt (k + 1)) := by
            ext t; simp only [Finset.mem_Ioc, Finset.mem_union]
            have := hendpt_mono k (k + 1) (Nat.le_succ k); omega
          have hdisj : Disjoint (Finset.Ioc 0 (endpt k)) (Finset.Ioc (endpt k) (endpt (k + 1))) := by
            rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Ioc] at h1 h2; omega
          rw [hsplit, Finset.sum_union hdisj]; ring
        have hg1 := abs_le.mp (hgrid_ok k (Finset.mem_range.mpr (by omega)))
        have hg2 := abs_le.mp (hgrid_ok (k + 1) (Finset.mem_range.mpr (by omega)))
        have hsl := hslice k hkK
        rw [abs_le]
        constructor <;>
          linarith only [hR_mono.1, hR_mono.2, hP_mono.1, hP_mono.2, hP_diff, hg1.1, hg1.2, hg2.1, hg2.2, hsl]
    have hsplitR : Rminus n a b = Rminus n 0 b - Rminus n 0 a := by
      unfold Rminus
      have hU : Finset.Ioc 0 b = Finset.Ioc 0 a ∪ Finset.Ioc a b := by
        ext t; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hD : Disjoint (Finset.Ioc 0 a) (Finset.Ioc a b) := by
        rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Ioc] at h1 h2; omega
      rw [hU, Finset.sum_union hD]; ring
    have hsplitP : PVminus z n a b = PVminus z n 0 b - PVminus z n 0 a := by
      unfold PVminus
      have hU : Finset.Ioc 0 b = Finset.Ioc 0 a ∪ Finset.Ioc a b := by
        ext t; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hD : Disjoint (Finset.Ioc 0 a) (Finset.Ioc a b) := by
        rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Ioc] at h1 h2; omega
      rw [hU, Finset.sum_union hD]; ring
    have hpb := hpref_bound b hbH
    have hpa := hpref_bound a (hab.trans hbH)
    have hpow_cmp : (z : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (z : ℝ) ^ (-(1 / 5 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hCA2 : 2 + 2 * (Real.exp 162 * (400 / θ) * 2) ≤ C_AD := le_max_right _ _
    have hrew : Rminus n a b - PVminus z n a b =
        (Rminus n 0 b - PVminus z n 0 b) - (Rminus n 0 a - PVminus z n 0 a) := by
      rw [hsplitR, hsplitP]; ring
    rw [hrew]
    calc
      |(Rminus n 0 b - PVminus z n 0 b) - (Rminus n 0 a - PVminus z n 0 a)|
        ≤ |Rminus n 0 b - PVminus z n 0 b| + |Rminus n 0 a - PVminus z n 0 a| := abs_sub _ _
      _ ≤ 2 * (h * (z : ℝ) ^ (-(1 / 4 : ℝ))) +
            2 * (Real.exp 162 * (400 / θ) * 2) * h * (z : ℝ) ^ (-(1 / 5 : ℝ)) := by
          linarith only [hpa, hpb]
      _ ≤ 2 * (h * (z : ℝ) ^ (-(1 / 5 : ℝ))) +
            2 * (Real.exp 162 * (400 / θ) * 2) * h * (z : ℝ) ^ (-(1 / 5 : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hpow_cmp hhpos.le
          linarith only [h1]
      _ = (2 + 2 * (Real.exp 162 * (400 / θ) * 2)) * h * (z : ℝ) ^ (-(1 / 5 : ℝ)) := by ring
      _ ≤ C_AD * h * (z : ℝ) ^ (-(1 / 5 : ℝ)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCA2 hhpos.le) (Real.rpow_nonneg hzpos.le _)
  have hsubBad : Iall.filter (fun n => ∃ a b : ℕ, a ≤ b ∧ b ≤ H ∧
      |Rminus n a b - PVminus z n a b| > C_AD * h * (z : ℝ) ^ (-(1 / 5 : ℝ))) ⊆ Bad := by
    intro n hn
    obtain ⟨hnI, a, b, hab, hbH, hgt⟩ := Finset.mem_filter.mp hn
    by_contra hnot
    linarith only [hgt, hgood_bound n hnI hnot a b hab hbH]
  exact (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsubBad)).trans hBad_card

end
end KcDev.WheelFourthMoment
