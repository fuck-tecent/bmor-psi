import Mathlib
import Main
import Conjectures.Goldbach.SingleNPrimeKthPowerGrh
import Conjectures.Goldbach.KcDeviationMomentInequality
import Conjectures.Goldbach.KcDeviationSquaresCount
import Conjectures.Goldbach.KcDeviationHigherPowers.F


open Finset Real MeasureTheory
open SingleN2sMain
open scoped BigOperators
noncomputable section
namespace KcHP

-- @@ ts_assembly

lemma ts_assembly_parseval (D : Finset ℤ) :
    ∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ 2 = (D.card : ℝ) := by
  have hceq :
      (((∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ 2 : ℝ) : ℂ)) = (D.card : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hpt : ∀ α : ℝ, ((‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ 2 : ℝ) : ℂ) =
        ∑ k₁ ∈ D, ∑ k₂ ∈ D, e (((k₁ - k₂ : ℤ) : ℝ) * α) := by
      intro α
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [← e_neg, ← e_add]; congr 1; push_cast; ring
    simp_rw [hpt]
    have hint2 : ∀ k₁ k₂ : ℤ, IntervalIntegrable (fun α : ℝ => e (((k₁ - k₂ : ℤ) : ℝ) * α)) volume 0 1 :=
      fun k₁ k₂ => (continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral_sum_finset _ _ 0 1 fun k₁ _ => intervalIntegrable_sum_finset _ _ 0 1 fun k₂ _ => hint2 k₁ k₂]
    calc ∑ k₁ ∈ D, ∫ α in (0 : ℝ)..1, ∑ k₂ ∈ D, e (((k₁ - k₂ : ℤ) : ℝ) * α)
        = ∑ k₁ ∈ D, ∑ k₂ ∈ D, (if k₁ - k₂ = 0 then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [intervalIntegral_sum_finset _ _ 0 1 fun k₂ _ => hint2 k₁ k₂]
          exact Finset.sum_congr rfl fun k₂ _ => integral_e_int (k₁ - k₂)
      _ = ∑ _k₁ ∈ D, (1 : ℂ) := by
          refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
          rw [Finset.sum_eq_single k₁]
          · simp
          · intro k₂ _ hne; rw [if_neg (sub_ne_zero.mpr hne.symm)]
          · intro hnot; exact absurd hk₁ hnot
      _ = (D.card : ℂ) := by simp
  have hre := congrArg Complex.re hceq
  simpa using hre

lemma ts_assembly_jensen {s : ℝ} (hs : 1 ≤ s) (D : Finset ℤ) (hDpos : 1 ≤ D.card) :
    (D.card : ℝ) ^ s ≤ ∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ (2 * s) := by
  let E (α : ℝ) : ℂ := Finset.sum D (fun k => e ((k : ℝ) * α))
  have hE_cont : Continuous E :=
    continuous_sum_finset _ _ fun k _ => continuous_e.comp (continuous_const.mul continuous_id)
  have hD_posR : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hDpos
  have hparseval : ∫ α in (0 : ℝ)..1, ‖E α‖ ^ 2 = (D.card : ℝ) := ts_assembly_parseval D
  rcases eq_or_lt_of_le hs with rfl | hs1
  · simp only [Real.rpow_one, mul_one]
    have h2 : ∀ α : ℝ, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ (2 : ℝ) = ‖E α‖ ^ 2 := fun α => Real.rpow_two ‖E α‖
    simp_rw [h2]; exact hparseval.ge
  · have hs_pos : 0 < s := by linarith
    have hw1 : 0 ≤ 1 / s := by positivity
    have hw2 : 0 ≤ 1 - 1 / s := by
      have : 1 / s ≤ 1 := (div_le_one hs_pos).mpr hs
      linarith
    have hwsum : 1 / s + (1 - 1 / s) = 1 := by ring
    have hpt : ∀ α : ℝ, ‖E α‖ ^ 2 * (D.card : ℝ) ^ (s - 1) ≤
        (1 / s) * ‖E α‖ ^ (2 * s) + (1 - 1 / s) * (D.card : ℝ) ^ s := by
      intro α
      have hy := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
        (Real.rpow_nonneg (norm_nonneg (E α)) (2 * s)) (Real.rpow_nonneg hD_posR.le s) hwsum
      have hL1 : (‖E α‖ ^ (2 * s)) ^ (1 / s) = ‖E α‖ ^ 2 := by
        rw [← Real.rpow_mul (norm_nonneg _), show 2 * s * (1 / s) = (2 : ℝ) by field_simp [hs_pos.ne'], Real.rpow_two]
      have hL2 : ((D.card : ℝ) ^ s) ^ (1 - 1 / s) = (D.card : ℝ) ^ (s - 1) := by
        rw [← Real.rpow_mul hD_posR.le]; congr 1; field_simp [hs_pos.ne']
      rwa [hL1, hL2] at hy
    have hint1 : IntervalIntegrable (fun α : ℝ => ‖E α‖ ^ 2 * (D.card : ℝ) ^ (s - 1)) volume 0 1 :=
      ((hE_cont.norm.pow 2).mul continuous_const).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun α : ℝ => ‖E α‖ ^ (2 * s)) volume 0 1 :=
      (hE_cont.norm.rpow_const (fun _ => Or.inr (by linarith))).intervalIntegrable 0 1
    have hm := intervalIntegral.integral_mono_on zero_le_one hint1
      ((hint2.const_mul (1 / s)).add intervalIntegrable_const) (fun α _ => hpt α)
    rw [intervalIntegral.integral_mul_const, hparseval,
      intervalIntegral.integral_add (hint2.const_mul (1 / s)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hm
    have hpow_add : (D.card : ℝ) * (D.card : ℝ) ^ (s - 1) = (D.card : ℝ) ^ s := by
      conv_lhs => arg 1; rw [← Real.rpow_one (D.card : ℝ)]
      rw [← Real.rpow_add hD_posR]; congr 1; ring
    rw [hpow_add] at hm
    have h1 : (1 / s) * (D.card : ℝ) ^ s ≤ (1 / s) * ∫ α in (0 : ℝ)..1, ‖E α‖ ^ (2 * s) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hs_pos.le
    rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hs_pos.ne', one_mul, one_mul] at h2
    exact h2

lemma ts_assembly_holder {s : ℝ} (hs : 1 ≤ s) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (f g : ℝ → ℝ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 1)))
    (hg_cont : Continuous g)
    (hf_nn : ∀ α, 0 ≤ f α) (hg_nn : ∀ α, 0 ≤ g α)
    (hf_bd : ∃ M : ℝ, ∀ α, f α ≤ M)
    (hI_f : ∫ α in (0 : ℝ)..1, (f α) ^ (2 * s / (2 * s - 1)) ≤ A)
    (hI_g : ∫ α in (0 : ℝ)..1, (g α) ^ (2 * s) ≤ B) :
    ∫ α in (0 : ℝ)..1, f α * g α ≤ A ^ ((2 * s - 1) / (2 * s)) * B ^ (1 / (2 * s)) := by
  set p : ℝ := 2 * s / (2 * s - 1)
  set q : ℝ := 2 * s
  have h2s_pos : 0 < 2 * s := by linarith
  have h2sm1_pos : 0 < 2 * s - 1 := by linarith
  have hp_pos : 0 < p := div_pos h2s_pos h2sm1_pos
  have hw1 : 0 ≤ 1 / p := by positivity
  have hw2 : 0 ≤ 1 / q := by positivity
  have hwsum : 1 / p + 1 / q = 1 := by dsimp only [p, q]; field_simp [h2s_pos.ne', h2sm1_pos.ne']; ring
  have hpt : ∀ α : ℝ, f α * g α / (A ^ (1 / p) * B ^ (1 / q)) ≤
      (1 / p) * ((f α) ^ p / A) + (1 / q) * ((g α) ^ q / B) := by
    intro α
    have hy := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (div_nonneg (Real.rpow_nonneg (hf_nn α) p) hA.le)
      (div_nonneg (Real.rpow_nonneg (hg_nn α) q) hB.le) hwsum
    have hL1 : ((f α) ^ p / A) ^ (1 / p) = f α / A ^ (1 / p) := by
      rw [Real.div_rpow (Real.rpow_nonneg (hf_nn α) p) hA.le,
        ← Real.rpow_mul (hf_nn α), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    have hL2 : ((g α) ^ q / B) ^ (1 / q) = g α / B ^ (1 / q) := by
      rw [Real.div_rpow (Real.rpow_nonneg (hg_nn α) q) hB.le,
        ← Real.rpow_mul (hg_nn α), mul_one_div_cancel h2s_pos.ne', Real.rpow_one]
    rw [hL1, hL2, div_mul_div_comm] at hy
    exact hy
  obtain ⟨M, hM⟩ := hf_bd
  have hMnn : 0 ≤ M := (hf_nn 0).trans (hM 0)
  have hfg_int : IntervalIntegrable (fun α : ℝ => f α * g α) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hgb : ∃ Mg : ℝ, ∀ α ∈ Set.Icc (0 : ℝ) 1, g α ≤ Mg := by
      obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
      exact ⟨Mg, fun α hα => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMg α hα)⟩
    obtain ⟨Mg, hMg⟩ := hgb
    have hMgnn : 0 ≤ Mg := (hg_nn 0).trans (hMg 0 ⟨le_rfl, zero_le_one⟩)
    have hfin : volume (Set.Ioc (0 : ℝ) 1) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    refine (integrable_const (M * Mg)).mono' (hf_meas.mul hg_cont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn α) (hg_nn α))]
    exact mul_le_mul (hM α) (hMg α ⟨hα.1.le, hα.2⟩) (hg_nn α) hMnn
  have hfp_int : IntervalIntegrable (fun α : ℝ => (f α) ^ p) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hfin : volume (Set.Ioc (0 : ℝ) 1) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    have hm_fp : AEStronglyMeasurable (fun α : ℝ => (f α) ^ p) (volume.restrict (Set.Ioc 0 1)) :=
      (Real.continuous_rpow_const hp_pos.le).comp_aestronglyMeasurable hf_meas
    refine (integrable_const (M ^ p)).mono' hm_fp (Filter.Eventually.of_forall fun α => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn α) p)]
    exact Real.rpow_le_rpow (hf_nn α) (hM α) hp_pos.le
  have hgq_int : IntervalIntegrable (fun α : ℝ => (g α) ^ q) volume 0 1 :=
    (hg_cont.rpow_const (fun _ => Or.inr h2s_pos.le)).intervalIntegrable 0 1
  have hm := intervalIntegral.integral_mono_on zero_le_one
    (hfg_int.div_const _)
    (((hfp_int.div_const A).const_mul (1 / p)).add ((hgq_int.div_const B).const_mul (1 / q)))
    (fun α _ => hpt α)
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add ((hfp_int.div_const A).const_mul (1 / p)) ((hgq_int.div_const B).const_mul (1 / q)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, intervalIntegral.integral_div] at hm
  have hRHS1 : (1 / p) * ((∫ α in (0 : ℝ)..1, (f α) ^ p) / A) + (1 / q) * ((∫ α in (0 : ℝ)..1, (g α) ^ q) / B) ≤ 1 := by
    have h1 : (∫ α in (0 : ℝ)..1, (f α) ^ p) / A ≤ 1 := (div_le_one hA).mpr hI_f
    have h2 : (∫ α in (0 : ℝ)..1, (g α) ^ q) / B ≤ 1 := (div_le_one hB).mpr hI_g
    have h3 : (1 / p) * ((∫ α in (0 : ℝ)..1, (f α) ^ p) / A) ≤ 1 / p := by
      have := mul_le_mul_of_nonneg_left h1 hw1; rwa [mul_one] at this
    have h4 : (1 / q) * ((∫ α in (0 : ℝ)..1, (g α) ^ q) / B) ≤ 1 / q := by
      have := mul_le_mul_of_nonneg_left h2 hw2; rwa [mul_one] at this
    linarith
  have hcomb := hm.trans hRHS1
  have hden_pos : 0 < A ^ (1 / p) * B ^ (1 / q) := mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)
  have hres := (div_le_one hden_pos).mp hcomb
  have h1p : 1 / p = (2 * s - 1) / (2 * s) := by dsimp only [p]; field_simp [h2s_pos.ne', h2sm1_pos.ne']
  rwa [h1p] at hres

lemma ts_assembly_contMS (X a q c r : ℕ) : Continuous (MS X a q c r) := by
  unfold MS
  have hV : Continuous (VS X) := by unfold VS e; fun_prop
  refine continuous_const.mul (continuous_sum_finset _ _ fun j _ => ?_)
  exact (continuous_const.mul ((hV.comp (continuous_id.div_const _)).pow 2)).mul
    (continuous_e.comp (continuous_const.mul (continuous_const.add (continuous_id.div_const _))).neg)

lemma ts_assembly_contGS (X a q : ℕ) : Continuous (GS X a q) := by
  unfold GS
  have hP : Continuous (PS X) := by unfold PS e; fun_prop
  refine continuous_const.mul (continuous_sum_finset _ _ fun j _ => ?_)
  exact ((hP.comp ((continuous_id.add continuous_const).div_const _)).pow 2).mul
    (continuous_e.comp (continuous_const.mul ((continuous_id.add continuous_const).div_const _)).neg)

lemma ts_assembly_measHS (X a q H Q : ℕ) (hH : 1 ≤ H) :
    AEStronglyMeasurable (fun α : ℝ => HS X a q H Q α) (volume.restrict (Set.Ioc 0 1)) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hD_meas : Measurable (fun β : ℝ => GMS X a q Q β - GS X a q β) := by
    have hGM : Measurable (GMS X a q Q) := by
      have hbase : Measurable (GMSbase X a q Q) := by
        unfold GMSbase
        have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
            Measurable (fun x : ℝ => (L.map fun t => (Set.Ico t.2.2.1 t.2.2.2).indicator
              (fun y => MS X a q t.1 t.2.1 (y - (t.1 : ℝ) / (t.2.1 : ℝ))) x).sum) := by
          intro L
          induction L with
          | nil => simp
          | cons t ts ih =>
            simp only [List.map_cons, List.sum_cons]
            exact (((ts_assembly_contMS X a q t.1 t.2.1).comp (continuous_id.sub continuous_const)).measurable.indicator measurableSet_Ico).add ih
        exact haux (fareyArcs Q)
      unfold GMS
      exact hbase.comp (measurable_id.sub
        ((measurable_from_top : Measurable (fun n : ℤ => (n : ℝ))).comp
          (Int.measurable_floor.comp (measurable_id.add measurable_const))))
    exact hGM.sub (ts_assembly_contGS X a q).measurable
  have hlo_le_hi : (-1 / (2 * (H : ℝ))) ≤ (1 / (2 * (H : ℝ))) := by
    have : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
    rw [neg_div]; linarith
  have hm2 : Measurable (Function.uncurry fun α η : ℝ =>
      ((phiHat H η : ℝ) : ℂ) * (GMS X a q Q (α - η) - GS X a q (α - η))) :=
    ((Complex.continuous_ofReal.measurable.comp (phiHat_continuous H).measurable).comp measurable_snd).mul
      (hD_meas.comp (measurable_fst.sub measurable_snd))
  have hsm := hm2.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))))
  have heq : (fun α : ℝ => HS X a q H Q α) =
      (fun α : ℝ => ∫ η in Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))),
        Function.uncurry (fun α η : ℝ => ((phiHat H η : ℝ) : ℂ) * (GMS X a q Q (α - η) - GS X a q (α - η))) (α, η)) := by
    ext α; unfold HS; dsimp only [Function.uncurry]; exact intervalIntegral.integral_of_le hlo_le_hi
  rw [heq]
  exact hsm.aestronglyMeasurable

lemma ts_assembly_term (u n : ℕ) :
    |(ArithmeticFunction.moebius u : ℝ) ^ 2 * (ramanujanSum u n).re / (Nat.totient u : ℝ) ^ 2| ≤
      (ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) := by
  by_cases hsq : Squarefree u
  · have hu1 : 0 < u := Nat.pos_of_ne_zero hsq.ne_zero
    have hphi : (0 : ℝ) < (Nat.totient u : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hu1
    have hc : (ramanujanSum u n).re = (ArithmeticFunction.moebius (u / Nat.gcd u n) : ℝ) *
        (Nat.totient (Nat.gcd u n) : ℝ) := by
      rw [ramanujanSum_squarefree hsq n]; simp
    rw [hc]
    have hg : Nat.gcd u n ∣ u := Nat.gcd_dvd_left u n
    have hphig : (Nat.totient (Nat.gcd u n) : ℝ) ≤ (Nat.totient u : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hu1) (Nat.totient_dvd_of_dvd hg)
    have hmu : |(ArithmeticFunction.moebius (u / Nat.gcd u n) : ℝ)| ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := u / Nat.gcd u n)
      exact_mod_cast this
    have hre : |(ArithmeticFunction.moebius (u / Nat.gcd u n) : ℝ) * (Nat.totient (Nat.gcd u n) : ℝ)| ≤
        (Nat.totient u : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.totient (Nat.gcd u n)))]
      calc _ ≤ 1 * (Nat.totient (Nat.gcd u n) : ℝ) := mul_le_mul_of_nonneg_right hmu (Nat.cast_nonneg _)
        _ ≤ _ := by linarith
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (ArithmeticFunction.moebius u : ℝ)),
      abs_of_nonneg (sq_nonneg (Nat.totient u : ℝ)), div_le_div_iff₀ (by positivity) hphi]
    have h0 : 0 ≤ (ArithmeticFunction.moebius u : ℝ) ^ 2 := sq_nonneg _
    calc (ArithmeticFunction.moebius u : ℝ) ^ 2 * |(ArithmeticFunction.moebius (u / Nat.gcd u n) : ℝ) *
          (Nat.totient (Nat.gcd u n) : ℝ)| * (Nat.totient u : ℝ)
        ≤ (ArithmeticFunction.moebius u : ℝ) ^ 2 * (Nat.totient u : ℝ) * (Nat.totient u : ℝ) := by
          gcongr
      _ = _ := by ring
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp

lemma ts_assembly_strunc {X q Q n : ℕ} (hq2 : 2 ≤ q) (hqX : q ≤ X) :
    |Strunc q Q n| ≤ 12 * Real.log (X : ℝ) * (Q : ℝ) := by
  unfold Strunc
  have hL : |localSingSeries q n| ≤ 12 * Real.log (X : ℝ) := by
    unfold localSingSeries
    rw [Complex.re_sum]
    have h1 : ∀ u ∈ q.divisors, |((((ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 2 : ℝ) : ℂ) *
        ramanujanSum u n).re| ≤ (ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) := by
      intro u _
      rw [Complex.re_ofReal_mul]
      have := ts_assembly_term u n
      have e1 : (ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 2 * (ramanujanSum u n).re =
          (ArithmeticFunction.moebius u : ℝ) ^ 2 * (ramanujanSum u n).re / (Nat.totient u : ℝ) ^ 2 := by ring
      rwa [e1]
    have hsub : q.divisors ⊆ Finset.Icc 1 q := by
      intro u hu
      have := Nat.mem_divisors.mp hu
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos this.1 (by omega), Nat.le_of_dvd (by omega) this.1⟩
    calc _ ≤ ∑ u ∈ q.divisors, |((((ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 2 : ℝ) : ℂ) *
          ramanujanSum u n).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ q.divisors, (ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) := Finset.sum_le_sum h1
      _ ≤ ∑ u ∈ Finset.Icc 1 q, (ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 12 * Real.log (q : ℝ) := sum_mu_sq_div_totient_le hq2
      _ ≤ 12 * Real.log (X : ℝ) := by
          have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
          have := Real.log_le_log hq0 (by exact_mod_cast hqX : (q : ℝ) ≤ (X : ℝ))
          linarith
  have hT : |∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q),
      (ArithmeticFunction.moebius r : ℝ) ^ 2 * (ramanujanSum r n).re / (Nat.totient r : ℝ) ^ 2| ≤ (Q : ℝ) := by
    have h1 : ∀ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q),
        |(ArithmeticFunction.moebius r : ℝ) ^ 2 * (ramanujanSum r n).re / (Nat.totient r : ℝ) ^ 2| ≤ 1 := by
      intro r _
      refine (ts_assembly_term r n).trans ?_
      by_cases hsq : Squarefree r
      · have hr1 : 0 < r := Nat.pos_of_ne_zero hsq.ne_zero
        have hphi : (1 : ℝ) ≤ (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
        have hmu : (ArithmeticFunction.moebius r : ℝ) ^ 2 ≤ 1 := by
          have := ArithmeticFunction.abs_moebius_le_one (n := r)
          have h' : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by exact_mod_cast this
          nlinarith [abs_nonneg (ArithmeticFunction.moebius r : ℝ), sq_abs (ArithmeticFunction.moebius r : ℝ)]
        rw [div_le_one (by linarith)]; linarith
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
    calc _ ≤ ∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q),
          |(ArithmeticFunction.moebius r : ℝ) ^ 2 * (ramanujanSum r n).re / (Nat.totient r : ℝ) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q), (1 : ℝ) := Finset.sum_le_sum h1
      _ ≤ ∑ r ∈ Finset.Icc 1 Q, (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => zero_le_one)
      _ = (Q : ℝ) := by simp
  rw [abs_mul]
  exact mul_le_mul hL hT (abs_nonneg _) (by
    have := abs_nonneg (localSingSeries q n); linarith)

lemma ts_assembly_scale {C_k ϑ : ℝ} {X H Q : ℕ} (hCk_pos : 0 < C_k)
    (hX0 : ⌈(50 * C_k + 10000) ^ 16⌉₊ ≤ X) (hH1 : 1 ≤ H) (hH2 : (H : ℝ) ^ 2 ≤ (X : ℝ))
    (h16 : 16 * Q ^ 2 ≤ H) (hϑ0 : 0 < ϑ) (hϑH : (H : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ϑ) (hXpos : (0 : ℝ) < (X : ℝ)) :
    (∀ n : ℕ, n ≤ X → C_k * (n : ℝ) ^ (3 / 4 : ℝ) ≤ ϑ * (X : ℝ) / 50) ∧
    12 * Real.log (X : ℝ) * (Q : ℝ) ≤ ϑ * (X : ℝ) / 50 := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  set R0 : ℝ := 50 * C_k + 10000 with hR0
  set r : ℝ := (X : ℝ) ^ (1 / 16 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hXpos _
  have hXr : (X : ℝ) = r ^ 16 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
  have hrR0 : R0 ≤ r := by
    by_contra hlt
    push_neg at hlt
    have h1 : r ^ 16 < R0 ^ 16 := pow_lt_pow_left₀ hlt hr0.le (by norm_num)
    have h2 : R0 ^ 16 ≤ (X : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hX0)
    linarith
  have hr1 : 10000 ≤ r := by
    have : 0 ≤ 50 * C_k := by positivity
    linarith
  have h1r : 1 ≤ r := by linarith
  have hlogXr : Real.log (X : ℝ) ≤ 16 * r := by
    rw [hXr, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast; linarith
  have hQr : (Q : ℝ) ≤ r ^ 4 := by
    by_contra hlt
    push_neg at hlt
    have h1 : (r ^ 4) ^ 4 < (Q : ℝ) ^ 4 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    have h16R : 16 * (Q : ℝ) ^ 2 ≤ (H : ℝ) := by exact_mod_cast h16
    have hQ4 : (Q : ℝ) ^ 4 ≤ (X : ℝ) := by
      have h0 : (0 : ℝ) ≤ 16 * (Q : ℝ) ^ 2 := by positivity
      have : (16 * (Q : ℝ) ^ 2) ^ 2 ≤ (H : ℝ) ^ 2 := pow_le_pow_left₀ h0 h16R 2
      nlinarith
    have : (r ^ 4) ^ 4 = r ^ 16 := by ring
    linarith
  have hϑr : 1 ≤ ϑ * r := by
    have hH8 : (H : ℝ) ^ (1 / 8 : ℝ) ≤ r := by
      by_contra hlt
      push_neg at hlt
      have h1 : r ^ 16 < ((H : ℝ) ^ (1 / 8 : ℝ)) ^ 16 := pow_lt_pow_left₀ hlt hr0.le (by norm_num)
      have h2 : ((H : ℝ) ^ (1 / 8 : ℝ)) ^ 16 = (H : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hHpos.le]; norm_num
      linarith
    have hpos8 : 0 < (H : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hHpos _
    rw [Real.rpow_neg hHpos.le] at hϑH
    have h1 : 1 ≤ ϑ * (H : ℝ) ^ (1 / 8 : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ hpos8] at hϑH; linarith
    have h2 : ϑ * (H : ℝ) ^ (1 / 8 : ℝ) ≤ ϑ * r := mul_le_mul_of_nonneg_left hH8 hϑ0.le
    linarith
  have hϑX : r ^ 15 ≤ ϑ * (X : ℝ) := by
    rw [hXr]
    have : ϑ * r ^ 16 = (ϑ * r) * r ^ 15 := by ring
    rw [this]
    exact le_mul_of_one_le_left (by positivity) hϑr
  refine ⟨fun n hnX => ?_, ?_⟩
  · have h34 : (n : ℝ) ^ (3 / 4 : ℝ) ≤ r ^ 12 := by
      have h1 : (n : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnX) (by norm_num)
      have h2 : (X : ℝ) ^ (3 / 4 : ℝ) = r ^ 12 := by
        rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
      linarith
    have h3 : r ≤ r ^ 3 := by
      calc r = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ 3 := pow_le_pow_right₀ h1r (by norm_num)
    have h1 : 50 * C_k ≤ r ^ 3 := by linarith
    have h2 : 50 * C_k * r ^ 12 ≤ r ^ 3 * r ^ 12 := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h4 : r ^ 3 * r ^ 12 = r ^ 15 := by ring
    have h5 : C_k * (n : ℝ) ^ (3 / 4 : ℝ) ≤ C_k * r ^ 12 := mul_le_mul_of_nonneg_left h34 hCk_pos.le
    linarith
  · have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
    have h1 : 12 * Real.log (X : ℝ) * (Q : ℝ) ≤ 12 * (16 * r) * (Q : ℝ) := by
      have := mul_le_mul_of_nonneg_right hlogXr hQ0
      linarith
    have h2 : 12 * (16 * r) * (Q : ℝ) ≤ 12 * (16 * r) * r ^ 4 :=
      mul_le_mul_of_nonneg_left hQr (by positivity)
    have h3 : r ≤ r ^ 10 := by
      calc r = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ 10 := pow_le_pow_right₀ h1r (by norm_num)
    have h4 : 9600 * r ^ 5 ≤ r ^ 10 * r ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : r ^ 10 * r ^ 5 = r ^ 15 := by ring
    have h6 : 12 * (16 * r) * r ^ 4 = 192 * r ^ 5 := by ring
    have h7 : 0 ≤ r ^ 5 := by positivity
    linarith

lemma ts_assembly_point {C_m C_k ϑ σ : ℝ} {X a q H Q : ℕ} {k : ℤ}
    (hCm : ∀ (X a q Q : ℕ) (k : ℤ) (n : ℕ),
      100 ≤ X → 2 ≤ q → Even q → 1 ≤ Q → q * Q ≤ X →
      (n : ℤ) = (a : ℤ) + (q : ℤ) * k → X ≤ 4 * n → 4 * n ≤ 3 * X →
      ‖(∫ β in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)), GMS X a q Q β * e (-((k : ℝ) * β))) -
          ((((n : ℝ) - 1) * Strunc q Q n : ℝ) : ℂ)‖ ≤
        C_m * Real.log (X : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ 4 / (X : ℝ))
    (hCk : ∀ X n : ℕ, 1 ≤ n → n ≤ X →
      |convX X n - KcSq.kR n| ≤ C_k * (n : ℝ) ^ (3 / 4 : ℝ))
    (hX100 : 100 ≤ X) (hq2 : 2 ≤ q) (hq_even : Even q) (hH1 : 1 ≤ H) (hQ1 : 1 ≤ Q)
    (hqQ : q * Q ≤ X) (hqH : 2000 * q * H ≤ X) (hqX : q ≤ X)
    (hXa : X ≤ 3 * a) (haX : 3 * a ≤ 2 * X) (hϑ0 : 0 < ϑ) (hσ : σ = 1 ∨ σ = -1)
    (hb1 : -(H : ℤ) ≤ k) (hb2 : k ≤ (H : ℤ))
    (herr_M : C_m * Real.log (X : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ 4 / (X : ℝ) ≤ ϑ * (X : ℝ) / 50)
    (herr_k : ∀ n : ℕ, n ≤ X → C_k * (n : ℝ) ^ (3 / 4 : ℝ) ≤ ϑ * (X : ℝ) / 50)
    (herr_S : 12 * Real.log (X : ℝ) * (Q : ℝ) ≤ ϑ * (X : ℝ) / 50)
    (hdev : ϑ * (((a : ℤ) + (q : ℤ) * k : ℤ) : ℝ) <
      σ * (KcSq.kR ((a : ℤ) + (q : ℤ) * k).toNat -
        (((a : ℤ) + (q : ℤ) * k : ℤ) : ℝ) * Strunc q Q ((a : ℤ) + (q : ℤ) * k).toNat)) :
    ϑ * (X : ℝ) / 24 ≤
      ((((-σ : ℝ)) : ℂ) * ∫ α in (0 : ℝ)..1, HS X a q H Q α * e (-((k : ℝ) * α))).re := by
  have hq1 : 1 ≤ q := by omega
  have hqk1 : (q : ℤ) * (-(H : ℤ)) ≤ (q : ℤ) * k := mul_le_mul_of_nonneg_left hb1 (by omega)
  have hqk2 : (q : ℤ) * k ≤ (q : ℤ) * (H : ℤ) := mul_le_mul_of_nonneg_left hb2 (by omega)
  have hqHZ : (2000 : ℤ) * (q : ℤ) * (H : ℤ) ≤ (X : ℤ) := by exact_mod_cast hqH
  have hXaZ : (X : ℤ) ≤ 3 * (a : ℤ) := by exact_mod_cast hXa
  have haXZ : 3 * (a : ℤ) ≤ 2 * (X : ℤ) := by exact_mod_cast haX
  have hqH0 : (0 : ℤ) ≤ (q : ℤ) * (H : ℤ) := by positivity
  have hpos_n : (0 : ℤ) ≤ (a : ℤ) + (q : ℤ) * k := by linarith only [hqk1, hqk2, hqHZ, hXaZ, haXZ, hqH0]
  set n : ℕ := ((a : ℤ) + (q : ℤ) * k).toNat with hn_def
  have hn_eq : (n : ℤ) = (a : ℤ) + (q : ℤ) * k := Int.toNat_of_nonneg hpos_n
  have hX4nZ : (X : ℤ) ≤ 4 * (n : ℤ) := by rw [hn_eq]; linarith only [hqk1, hqk2, hqHZ, hXaZ, haXZ, hqH0]
  have h4nZ : 4 * (n : ℤ) ≤ 3 * (X : ℤ) := by rw [hn_eq]; linarith only [hqk1, hqk2, hqHZ, hXaZ, haXZ, hqH0]
  have hX4n : X ≤ 4 * n := by exact_mod_cast hX4nZ
  have h4n : 4 * n ≤ 3 * X := by exact_mod_cast h4nZ
  have hn1 : 1 ≤ n := by omega
  have hnX : n ≤ X := by omega
  have hcast : (((a : ℤ) + (q : ℤ) * k : ℤ) : ℝ) = (n : ℝ) := by
    rw [← hn_eq]; simp
  rw [hcast] at hdev
  have hfour := hs_fourier (X := X) (Q := Q) hq1 hH1 hn_eq
  have hM := hCm X a q Q k n hX100 hq2 hq_even hQ1 hqQ hn_eq hX4n h4n
  set G := (∫ β in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)), GMS X a q Q β * e (-((k : ℝ) * β)))
    with hG
  have hMre : |G.re - ((n : ℝ) - 1) * Strunc q Q n| ≤ ϑ * (X : ℝ) / 50 := by
    refine le_trans ?_ (hM.trans herr_M)
    have := Complex.abs_re_le_norm (G - ((((n : ℝ) - 1) * Strunc q Q n : ℝ) : ℂ))
    rwa [Complex.sub_re, Complex.ofReal_re] at this
  have hconv : |convX X n - KcSq.kR n| ≤ ϑ * (X : ℝ) / 50 :=
    (hCk X n hn1 hnX).trans (herr_k n hnX)
  have hS : |Strunc q Q n| ≤ ϑ * (X : ℝ) / 50 := (ts_assembly_strunc hq2 hqX).trans herr_S
  have hphi := phiPhys_ge_on_H hH1 hb1 hb2
  have hϑn : ϑ * (X : ℝ) / 4 ≤ ϑ * (n : ℝ) := by
    have h1 : (X : ℝ) / 4 ≤ (n : ℝ) := by
      have : (X : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hX4n
      linarith
    have := mul_le_mul_of_nonneg_left h1 hϑ0.le
    linarith
  set Sn := Strunc q Q n with hSn
  have hinner : ϑ * (X : ℝ) / 8 ≤ σ * (convX X n - G.re) := by
    have habs1 := abs_le.mp hMre
    have habs2 := abs_le.mp hconv
    have habs3 := abs_le.mp hS
    have hXp : (0 : ℝ) ≤ ϑ * (X : ℝ) := by positivity
    rcases hσ with rfl | rfl
    · linarith
    · linarith
  rw [hfour, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
  have h0 : 0 ≤ σ * (convX X n - G.re) := le_trans (by positivity) hinner
  have h3 : 0 ≤ (phiPhys H k - 1 / 3) * (σ * (convX X n - G.re)) := mul_nonneg (by linarith) h0
  nlinarith

lemma ts_assembly_point2 {C_m C_k ϑ σ : ℝ} {X a q H Q : ℕ} {k : ℤ}
    (hCm : ∀ (X a q Q : ℕ) (k : ℤ) (n : ℕ),
      100 ≤ X → 2 ≤ q → Even q → 1 ≤ Q → q * Q ≤ X →
      (n : ℤ) = (a : ℤ) + (q : ℤ) * k → X ≤ 4 * n → 4 * n ≤ 3 * X →
      ‖(∫ β in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)), GMS X a q Q β * e (-((k : ℝ) * β))) -
          ((((n : ℝ) - 1) * Strunc q Q n : ℝ) : ℂ)‖ ≤
        C_m * Real.log (X : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ 4 / (X : ℝ))
    (hCk : ∀ X n : ℕ, 1 ≤ n → n ≤ X →
      |convX X n - KcSq.kR n| ≤ C_k * (n : ℝ) ^ (3 / 4 : ℝ))
    (hX100 : 100 ≤ X) (hq2 : 2 ≤ q) (hq_even : Even q) (hH1 : 1 ≤ H) (hQ1 : 1 ≤ Q)
    (hqQ : q * Q ≤ X) (hqH : 2000 * q * H ≤ X) (hqX : q ≤ X)
    (hXa : X + 4 * (q * H) ≤ 4 * a) (haX : 4 * a + 4 * (q * H) ≤ 3 * X) (hϑ0 : 0 < ϑ) (hσ : σ = 1 ∨ σ = -1)
    (hb1 : -(H : ℤ) ≤ k) (hb2 : k ≤ (H : ℤ))
    (herr_M : C_m * Real.log (X : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ 4 / (X : ℝ) ≤ ϑ * (X : ℝ) / 50)
    (herr_k : ∀ n : ℕ, n ≤ X → C_k * (n : ℝ) ^ (3 / 4 : ℝ) ≤ ϑ * (X : ℝ) / 50)
    (herr_S : 12 * Real.log (X : ℝ) * (Q : ℝ) ≤ ϑ * (X : ℝ) / 50)
    (hdev : ϑ * (((a : ℤ) + (q : ℤ) * k : ℤ) : ℝ) <
      σ * (KcSq.kR ((a : ℤ) + (q : ℤ) * k).toNat -
        (((a : ℤ) + (q : ℤ) * k : ℤ) : ℝ) * Strunc q Q ((a : ℤ) + (q : ℤ) * k).toNat)) :
    ϑ * (X : ℝ) / 24 ≤
      ((((-σ : ℝ)) : ℂ) * ∫ α in (0 : ℝ)..1, HS X a q H Q α * e (-((k : ℝ) * α))).re := by
  have hq1 : 1 ≤ q := by omega
  have hqk1 : (q : ℤ) * (-(H : ℤ)) ≤ (q : ℤ) * k := mul_le_mul_of_nonneg_left hb1 (by omega)
  have hqk2 : (q : ℤ) * k ≤ (q : ℤ) * (H : ℤ) := mul_le_mul_of_nonneg_left hb2 (by omega)
  have hqHZ : (2000 : ℤ) * (q : ℤ) * (H : ℤ) ≤ (X : ℤ) := by exact_mod_cast hqH
  have hXaZ : (X : ℤ) + 4 * ((q : ℤ) * (H : ℤ)) ≤ 4 * (a : ℤ) := by exact_mod_cast hXa
  have haXZ : 4 * (a : ℤ) + 4 * ((q : ℤ) * (H : ℤ)) ≤ 3 * (X : ℤ) := by exact_mod_cast haX
  have hqH0 : (0 : ℤ) ≤ (q : ℤ) * (H : ℤ) := by positivity
  have hpos_n : (0 : ℤ) ≤ (a : ℤ) + (q : ℤ) * k := by linarith only [hqk1, hqk2, hqHZ, hXaZ, haXZ, hqH0]
  set n : ℕ := ((a : ℤ) + (q : ℤ) * k).toNat with hn_def
  have hn_eq : (n : ℤ) = (a : ℤ) + (q : ℤ) * k := Int.toNat_of_nonneg hpos_n
  have hX4nZ : (X : ℤ) ≤ 4 * (n : ℤ) := by rw [hn_eq]; linarith only [hqk1, hqk2, hqHZ, hXaZ, haXZ, hqH0]
  have h4nZ : 4 * (n : ℤ) ≤ 3 * (X : ℤ) := by rw [hn_eq]; linarith only [hqk1, hqk2, hqHZ, hXaZ, haXZ, hqH0]
  have hX4n : X ≤ 4 * n := by exact_mod_cast hX4nZ
  have h4n : 4 * n ≤ 3 * X := by exact_mod_cast h4nZ
  have hn1 : 1 ≤ n := by omega
  have hnX : n ≤ X := by omega
  have hcast : (((a : ℤ) + (q : ℤ) * k : ℤ) : ℝ) = (n : ℝ) := by
    rw [← hn_eq]; simp
  rw [hcast] at hdev
  have hfour := hs_fourier (X := X) (Q := Q) hq1 hH1 hn_eq
  have hM := hCm X a q Q k n hX100 hq2 hq_even hQ1 hqQ hn_eq hX4n h4n
  set G := (∫ β in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)), GMS X a q Q β * e (-((k : ℝ) * β)))
    with hG
  have hMre : |G.re - ((n : ℝ) - 1) * Strunc q Q n| ≤ ϑ * (X : ℝ) / 50 := by
    refine le_trans ?_ (hM.trans herr_M)
    have := Complex.abs_re_le_norm (G - ((((n : ℝ) - 1) * Strunc q Q n : ℝ) : ℂ))
    rwa [Complex.sub_re, Complex.ofReal_re] at this
  have hconv : |convX X n - KcSq.kR n| ≤ ϑ * (X : ℝ) / 50 :=
    (hCk X n hn1 hnX).trans (herr_k n hnX)
  have hS : |Strunc q Q n| ≤ ϑ * (X : ℝ) / 50 := (ts_assembly_strunc hq2 hqX).trans herr_S
  have hphi := phiPhys_ge_on_H hH1 hb1 hb2
  have hϑn : ϑ * (X : ℝ) / 4 ≤ ϑ * (n : ℝ) := by
    have h1 : (X : ℝ) / 4 ≤ (n : ℝ) := by
      have : (X : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hX4n
      linarith
    have := mul_le_mul_of_nonneg_left h1 hϑ0.le
    linarith
  set Sn := Strunc q Q n with hSn
  have hinner : ϑ * (X : ℝ) / 8 ≤ σ * (convX X n - G.re) := by
    have habs1 := abs_le.mp hMre
    have habs2 := abs_le.mp hconv
    have habs3 := abs_le.mp hS
    have hXp : (0 : ℝ) ≤ ϑ * (X : ℝ) := by positivity
    rcases hσ with rfl | rfl
    · linarith
    · linarith
  rw [hfour, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
  have h0 : 0 ≤ σ * (convX X n - G.re) := le_trans (by positivity) hinner
  have h3 : 0 ≤ (phiPhys H k - 1 / 3) * (σ * (convX X n - G.re)) := mul_nonneg (by linarith) h0
  nlinarith

lemma ts_assembly_final {s : ℕ} (hs : 1 ≤ s) {C_sup C_L1 ϑ σ : ℝ} {X a q H Q : ℕ} {D : Finset ℤ}
    (hCsup_pos : 0 < C_sup) (hCL1_pos : 0 < C_L1) (hϑ0 : 0 < ϑ) (hXpos : (0 : ℝ) < (X : ℝ))
    (hH1 : 1 ≤ H) (hlogX1 : 1 ≤ Real.log (X : ℝ)) (hlogH1 : 1 ≤ Real.log (H : ℝ))
    (hsup : ∀ α : ℝ, ‖HS X a q H Q α‖ ≤
      C_sup * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (H : ℝ)) ^ 2)
    (hL1 : ∫ α in (0 : ℝ)..1, ‖HS X a q H Q α‖ ≤ C_L1 * (X : ℝ) * Real.log (X : ℝ))
    (hσ : σ = 1 ∨ σ = -1)
    (hk_lower : ∀ k ∈ D, ϑ * (X : ℝ) / 24 ≤
      ((((-σ : ℝ)) : ℂ) * ∫ α in (0 : ℝ)..1, HS X a q H Q α * e (-((k : ℝ) * α))).re) :
    (D.card : ℝ) ^ (2 * s) ≤
      (24 : ℝ) ^ (2 * s) * C_sup * C_L1 ^ (2 * s - 1) * (1 / ϑ) ^ (2 * s) * (Real.log (X : ℝ)) ^ (2 * s + 1) *
        (Real.log (H : ℝ)) ^ (2 * s) * Real.sqrt (H : ℝ) * combEnergy D (2 * s) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * s = N + 1 := ⟨2 * s - 1, by omega⟩
  have hN1 : 1 ≤ N := by omega
  have hNs : 2 * s - 1 = N := by omega
  have hN2 : 2 * s + 1 = N + 2 := by omega
  let E (α : ℝ) : ℂ := Finset.sum D (fun k => e ((k : ℝ) * α))
  have hE_cont : Continuous E :=
    continuous_sum_finset _ _ fun k _ => continuous_e.comp (continuous_const.mul continuous_id)
  have hCE_eq : combEnergy D (2 * s) = ∫ α in (0 : ℝ)..1, ‖E α‖ ^ (2 * s) := by
    unfold combEnergy
    refine intervalIntegral.integral_congr fun α _ => ?_
    dsimp only [E]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold e; congr 1; push_cast; ring
  have hCE_nn : 0 ≤ combEnergy D (2 * s) := by
    unfold combEnergy
    exact intervalIntegral.integral_nonneg zero_le_one (fun α _ => by positivity)
  have hHsq : 0 ≤ Real.sqrt (H : ℝ) := Real.sqrt_nonneg _
  rcases Nat.eq_zero_or_pos D.card with hD0 | hD1
  · rw [hD0, Nat.cast_zero, zero_pow (by omega)]
    have : (0 : ℝ) ≤ Real.log (X : ℝ) := by linarith
    have : (0 : ℝ) ≤ Real.log (H : ℝ) := by linarith
    positivity
  set s' : ℝ := (s : ℝ) with hs'
  have hs1 : (1 : ℝ) ≤ s' := by rw [hs']; exact_mod_cast hs
  have h2s : (2 * s' : ℝ) = ((N + 1 : ℕ) : ℝ) := by
    rw [hs', ← hN]; push_cast; ring
  have h2sm1 : (2 * s' - 1 : ℝ) = (N : ℝ) := by
    have : (2 * s' : ℝ) = (N : ℝ) + 1 := by rw [h2s]; push_cast; ring
    linarith
  set I_E : ℝ := ∫ α in (0 : ℝ)..1, ‖E α‖ ^ (2 * s') with hI_E
  have hI_eq : I_E = combEnergy D (2 * s) := by
    rw [hCE_eq, hI_E, hN]
    refine intervalIntegral.integral_congr fun α _ => ?_
    rw [h2s, Real.rpow_natCast]
  have hD_posR : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hD1
  have hJ : (D.card : ℝ) ^ s' ≤ I_E := ts_assembly_jensen hs1 D hD1
  have hI_E_pos : 0 < I_E := lt_of_lt_of_le (Real.rpow_pos_of_pos hD_posR s') hJ
  have hH_meas := ts_assembly_measHS X a q H Q hH1
  set M_inf : ℝ := C_sup * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (H : ℝ)) ^ 2
    with hMinf
  set M_1 : ℝ := C_L1 * (X : ℝ) * Real.log (X : ℝ) with hM1
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hMinf_pos : 0 < M_inf := by
    have : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hHpos
    have : 0 < Real.log (X : ℝ) := by linarith
    have : 0 < Real.log (H : ℝ) := by linarith
    positivity
  have hM1_pos : 0 < M_1 := by
    have : 0 < Real.log (X : ℝ) := by linarith
    positivity
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hH_int_e : ∀ k ∈ D, IntervalIntegrable (fun α : ℝ => HS X a q H Q α * e (-((k : ℝ) * α))) volume 0 1 := by
    intro k _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (integrable_const M_inf).mono'
      (hH_meas.mul (continuous_e.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun α => by rw [norm_mul, norm_e, mul_one]; exact hsup α)
  have hsum_lower : (D.card : ℝ) * (ϑ * (X : ℝ) / 24) ≤ ∫ α in (0 : ℝ)..1, ‖HS X a q H Q α‖ * ‖E α‖ := by
    have h1 : (D.card : ℝ) * (ϑ * (X : ℝ) / 24) ≤
        ((((-σ : ℝ)) : ℂ) * ∑ k ∈ D, ∫ α in (0 : ℝ)..1, HS X a q H Q α * e (-((k : ℝ) * α))).re := by
      rw [Finset.mul_sum, Complex.re_sum]
      calc (D.card : ℝ) * (ϑ * (X : ℝ) / 24)
          = ∑ _k ∈ D, ϑ * (X : ℝ) / 24 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hk_lower
    have hsum_eq : ∑ k ∈ D, ∫ α in (0 : ℝ)..1, HS X a q H Q α * e (-((k : ℝ) * α)) =
        ∫ α in (0 : ℝ)..1, HS X a q H Q α * starRingEnd ℂ (E α) := by
      rw [← intervalIntegral_sum_finset _ _ 0 1 hH_int_e]
      refine intervalIntegral.integral_congr fun α _ => ?_
      dsimp only [E]; rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [← e_neg]
    rw [hsum_eq] at h1
    have h2 := h1.trans (Complex.re_le_norm _)
    have hσn : ‖(((-σ : ℝ)) : ℂ)‖ = 1 := by
      rw [Complex.norm_real]; rcases hσ with rfl | rfl <;> norm_num
    rw [norm_mul, hσn, one_mul] at h2
    have h3 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun α => HS X a q H Q α * starRingEnd ℂ (E α)) zero_le_one
    have h4 : (∫ α in (0 : ℝ)..1, ‖HS X a q H Q α * starRingEnd ℂ (E α)‖) =
        ∫ α in (0 : ℝ)..1, ‖HS X a q H Q α‖ * ‖E α‖ :=
      intervalIntegral.integral_congr fun α _ => by rw [norm_mul, Complex.norm_conj]
    exact h2.trans (h3.trans_eq h4)
  set p' : ℝ := 2 * s' / (2 * s' - 1)
  have h2s_pos : 0 < 2 * s' := by linarith
  have h2sm1_pos : 0 < 2 * s' - 1 := by linarith
  have hp'_sub1 : p' - 1 = 1 / (2 * s' - 1) := by dsimp only [p']; field_simp [h2sm1_pos.ne']; ring
  have hp'_pos : 0 < p' := div_pos h2s_pos h2sm1_pos
  set A_p : ℝ := M_inf ^ (p' - 1) * M_1
  have hAp_pos : 0 < A_p := mul_pos (Real.rpow_pos_of_pos hMinf_pos _) hM1_pos
  have hH_Lp : ∫ α in (0 : ℝ)..1, ‖HS X a q H Q α‖ ^ p' ≤ A_p := by
    have hpt : ∀ α : ℝ, ‖HS X a q H Q α‖ ^ p' ≤ M_inf ^ (p' - 1) * ‖HS X a q H Q α‖ := fun α => by
      by_cases h0 : ‖HS X a q H Q α‖ = 0
      · rw [h0, Real.zero_rpow hp'_pos.ne', mul_zero]
      · have hpos : 0 < ‖HS X a q H Q α‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hsp : ‖HS X a q H Q α‖ ^ p' = ‖HS X a q H Q α‖ ^ (p' - 1) * ‖HS X a q H Q α‖ := by
          conv_rhs => arg 2; rw [← Real.rpow_one ‖HS X a q H Q α‖]
          rw [← Real.rpow_add hpos]; congr 1; ring
        rw [hsp]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hsup α) (by rw [hp'_sub1]; positivity)) (norm_nonneg _)
    have hLp_int : IntervalIntegrable (fun α : ℝ => ‖HS X a q H Q α‖ ^ p') volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine (integrable_const (M_inf ^ p')).mono'
        ((Real.continuous_rpow_const hp'_pos.le).comp_aestronglyMeasurable hH_meas.norm)
        (Filter.Eventually.of_forall fun α => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p')]
          exact Real.rpow_le_rpow (norm_nonneg _) (hsup α) hp'_pos.le)
    have hL1_int : IntervalIntegrable (fun α : ℝ => ‖HS X a q H Q α‖) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine (integrable_const M_inf).mono' hH_meas.norm
        (Filter.Eventually.of_forall fun α => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hsup α)
    have hm := intervalIntegral.integral_mono_on zero_le_one hLp_int (hL1_int.const_mul _) (fun α _ => hpt α)
    rw [intervalIntegral.integral_const_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hL1 (Real.rpow_nonneg hMinf_pos.le _))
  have hhold := ts_assembly_holder hs1 hAp_pos hI_E_pos
    (fun α => ‖HS X a q H Q α‖) (fun α => ‖E α‖) hH_meas.norm hE_cont.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) ⟨M_inf, hsup⟩ hH_Lp le_rfl
  have hmain := hsum_lower.trans hhold
  have hlhs_nn : (0 : ℝ) ≤ (D.card : ℝ) * (ϑ * (X : ℝ) / 24) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hϑ0.le hXpos.le) (by norm_num))
  have hpow := Real.rpow_le_rpow hlhs_nn hmain h2s_pos.le
  rw [Real.mul_rpow (Real.rpow_nonneg hAp_pos.le _) (Real.rpow_nonneg hI_E_pos.le _),
    ← Real.rpow_mul hAp_pos.le, ← Real.rpow_mul hI_E_pos.le,
    div_mul_cancel₀ _ h2s_pos.ne', one_div_mul_cancel h2s_pos.ne', Real.rpow_one] at hpow
  have hAp_pow : A_p ^ (2 * s' - 1) = M_inf * M_1 ^ N := by
    dsimp only [A_p]
    rw [Real.mul_rpow (Real.rpow_nonneg hMinf_pos.le _) hM1_pos.le,
      ← Real.rpow_mul hMinf_pos.le, hp'_sub1, one_div_mul_cancel h2sm1_pos.ne', Real.rpow_one,
      h2sm1, Real.rpow_natCast]
  rw [hAp_pow, h2s, Real.rpow_natCast, hI_eq] at hpow
  -- hpow : (card * (ϑ X / 24)) ^ (N+1) ≤ M_inf * M_1 ^ N * combEnergy
  set CE := combEnergy D (2 * s) with hCE
  rw [hN2, hNs, hN]
  set t : ℝ := ϑ * (X : ℝ) / 24 with ht
  have ht_pos : 0 < t := by positivity
  have hlogH_pow : Real.log (H : ℝ) ^ 2 ≤ Real.log (H : ℝ) ^ (N + 1) :=
    pow_le_pow_right₀ hlogH1 (by omega)
  have hkey : t ^ (N + 1) * ((24 : ℝ) ^ (N + 1) * C_sup * C_L1 ^ N * (1 / ϑ) ^ (N + 1) *
      Real.log (X : ℝ) ^ (N + 2) * Real.log (H : ℝ) ^ 2 * Real.sqrt (H : ℝ) * CE) = M_inf * M_1 ^ N * CE := by
    have h1 : t ^ (N + 1) * (24 : ℝ) ^ (N + 1) * (1 / ϑ) ^ (N + 1) = (X : ℝ) ^ (N + 1) := by
      rw [← mul_pow, ← mul_pow]; congr 1; rw [ht]; field_simp
    calc _ = (t ^ (N + 1) * (24 : ℝ) ^ (N + 1) * (1 / ϑ) ^ (N + 1)) * (C_sup * C_L1 ^ N *
          Real.log (X : ℝ) ^ (N + 2) * Real.log (H : ℝ) ^ 2 * Real.sqrt (H : ℝ) * CE) := by ring
      _ = _ := by rw [h1, hMinf, hM1]; ring
  rw [mul_pow, ← hkey] at hpow
  have hle := le_of_mul_le_mul_right (by linarith [hpow] : (D.card : ℝ) ^ (N + 1) * t ^ (N + 1) ≤
      ((24 : ℝ) ^ (N + 1) * C_sup * C_L1 ^ N * (1 / ϑ) ^ (N + 1) *
      Real.log (X : ℝ) ^ (N + 2) * Real.log (H : ℝ) ^ 2 * Real.sqrt (H : ℝ) * CE) * t ^ (N + 1))
    (pow_pos ht_pos _)
  refine hle.trans ?_
  have hX0 : 0 ≤ Real.log (X : ℝ) := by linarith
  have hnn : 0 ≤ (24 : ℝ) ^ (N + 1) * C_sup * C_L1 ^ N * (1 / ϑ) ^ (N + 1) * Real.log (X : ℝ) ^ (N + 2) := by
    positivity
  have := mul_le_mul_of_nonneg_left hlogH_pow hnn
  have := mul_le_mul_of_nonneg_right this (mul_nonneg hHsq hCE_nn)
  linarith


lemma ts_assembly_finalF {s : ℕ} (hs : 1 ≤ s) {C_sup C_L1 ϑ σ : ℝ} {X H : ℕ} {D : Finset ℤ}
    (hCsup_pos : 0 < C_sup) (hCL1_pos : 0 < C_L1) (hϑ0 : 0 < ϑ) (hXpos : (0 : ℝ) < (X : ℝ))
    (hH1 : 1 ≤ H) (hlogX1 : 1 ≤ Real.log (X : ℝ)) (hlogH1 : 1 ≤ Real.log (H : ℝ))
    (F : ℝ → ℂ) (hF_meas : AEStronglyMeasurable F (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hsup : ∀ α : ℝ, ‖F α‖ ≤
      C_sup * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (H : ℝ)) ^ 2)
    (hL1 : ∫ α in (0 : ℝ)..1, ‖F α‖ ≤ C_L1 * (X : ℝ) * Real.log (X : ℝ))
    (hσ : σ = 1 ∨ σ = -1)
    (hk_lower : ∀ k ∈ D, ϑ * (X : ℝ) / 24 ≤
      ((((-σ : ℝ)) : ℂ) * ∫ α in (0 : ℝ)..1, F α * e (-((k : ℝ) * α))).re) :
    (D.card : ℝ) ^ (2 * s) ≤
      (24 : ℝ) ^ (2 * s) * C_sup * C_L1 ^ (2 * s - 1) * (1 / ϑ) ^ (2 * s) * (Real.log (X : ℝ)) ^ (2 * s + 1) *
        (Real.log (H : ℝ)) ^ (2 * s) * Real.sqrt (H : ℝ) * combEnergy D (2 * s) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * s = N + 1 := ⟨2 * s - 1, by omega⟩
  have hN1 : 1 ≤ N := by omega
  have hNs : 2 * s - 1 = N := by omega
  have hN2 : 2 * s + 1 = N + 2 := by omega
  let E (α : ℝ) : ℂ := Finset.sum D (fun k => e ((k : ℝ) * α))
  have hE_cont : Continuous E :=
    continuous_sum_finset _ _ fun k _ => continuous_e.comp (continuous_const.mul continuous_id)
  have hCE_eq : combEnergy D (2 * s) = ∫ α in (0 : ℝ)..1, ‖E α‖ ^ (2 * s) := by
    unfold combEnergy
    refine intervalIntegral.integral_congr fun α _ => ?_
    dsimp only [E]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold e; congr 1; push_cast; ring
  have hCE_nn : 0 ≤ combEnergy D (2 * s) := by
    unfold combEnergy
    exact intervalIntegral.integral_nonneg zero_le_one (fun α _ => by positivity)
  have hHsq : 0 ≤ Real.sqrt (H : ℝ) := Real.sqrt_nonneg _
  rcases Nat.eq_zero_or_pos D.card with hD0 | hD1
  · rw [hD0, Nat.cast_zero, zero_pow (by omega)]
    have : (0 : ℝ) ≤ Real.log (X : ℝ) := by linarith
    have : (0 : ℝ) ≤ Real.log (H : ℝ) := by linarith
    positivity
  set s' : ℝ := (s : ℝ) with hs'
  have hs1 : (1 : ℝ) ≤ s' := by rw [hs']; exact_mod_cast hs
  have h2s : (2 * s' : ℝ) = ((N + 1 : ℕ) : ℝ) := by
    rw [hs', ← hN]; push_cast; ring
  have h2sm1 : (2 * s' - 1 : ℝ) = (N : ℝ) := by
    have : (2 * s' : ℝ) = (N : ℝ) + 1 := by rw [h2s]; push_cast; ring
    linarith
  set I_E : ℝ := ∫ α in (0 : ℝ)..1, ‖E α‖ ^ (2 * s') with hI_E
  have hI_eq : I_E = combEnergy D (2 * s) := by
    rw [hCE_eq, hI_E, hN]
    refine intervalIntegral.integral_congr fun α _ => ?_
    rw [h2s, Real.rpow_natCast]
  have hD_posR : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hD1
  have hJ : (D.card : ℝ) ^ s' ≤ I_E := ts_assembly_jensen hs1 D hD1
  have hI_E_pos : 0 < I_E := lt_of_lt_of_le (Real.rpow_pos_of_pos hD_posR s') hJ
  have hH_meas := hF_meas
  set M_inf : ℝ := C_sup * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (H : ℝ)) ^ 2
    with hMinf
  set M_1 : ℝ := C_L1 * (X : ℝ) * Real.log (X : ℝ) with hM1
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hMinf_pos : 0 < M_inf := by
    have : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hHpos
    have : 0 < Real.log (X : ℝ) := by linarith
    have : 0 < Real.log (H : ℝ) := by linarith
    positivity
  have hM1_pos : 0 < M_1 := by
    have : 0 < Real.log (X : ℝ) := by linarith
    positivity
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hH_int_e : ∀ k ∈ D, IntervalIntegrable (fun α : ℝ => F α * e (-((k : ℝ) * α))) volume 0 1 := by
    intro k _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (integrable_const M_inf).mono'
      (hH_meas.mul (continuous_e.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun α => by rw [norm_mul, norm_e, mul_one]; exact hsup α)
  have hsum_lower : (D.card : ℝ) * (ϑ * (X : ℝ) / 24) ≤ ∫ α in (0 : ℝ)..1, ‖F α‖ * ‖E α‖ := by
    have h1 : (D.card : ℝ) * (ϑ * (X : ℝ) / 24) ≤
        ((((-σ : ℝ)) : ℂ) * ∑ k ∈ D, ∫ α in (0 : ℝ)..1, F α * e (-((k : ℝ) * α))).re := by
      rw [Finset.mul_sum, Complex.re_sum]
      calc (D.card : ℝ) * (ϑ * (X : ℝ) / 24)
          = ∑ _k ∈ D, ϑ * (X : ℝ) / 24 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hk_lower
    have hsum_eq : ∑ k ∈ D, ∫ α in (0 : ℝ)..1, F α * e (-((k : ℝ) * α)) =
        ∫ α in (0 : ℝ)..1, F α * starRingEnd ℂ (E α) := by
      rw [← intervalIntegral_sum_finset _ _ 0 1 hH_int_e]
      refine intervalIntegral.integral_congr fun α _ => ?_
      dsimp only [E]; rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [← e_neg]
    rw [hsum_eq] at h1
    have h2 := h1.trans (Complex.re_le_norm _)
    have hσn : ‖(((-σ : ℝ)) : ℂ)‖ = 1 := by
      rw [Complex.norm_real]; rcases hσ with rfl | rfl <;> norm_num
    rw [norm_mul, hσn, one_mul] at h2
    have h3 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun α => F α * starRingEnd ℂ (E α)) zero_le_one
    have h4 : (∫ α in (0 : ℝ)..1, ‖F α * starRingEnd ℂ (E α)‖) =
        ∫ α in (0 : ℝ)..1, ‖F α‖ * ‖E α‖ :=
      intervalIntegral.integral_congr fun α _ => by rw [norm_mul, Complex.norm_conj]
    exact h2.trans (h3.trans_eq h4)
  set p' : ℝ := 2 * s' / (2 * s' - 1)
  have h2s_pos : 0 < 2 * s' := by linarith
  have h2sm1_pos : 0 < 2 * s' - 1 := by linarith
  have hp'_sub1 : p' - 1 = 1 / (2 * s' - 1) := by dsimp only [p']; field_simp [h2sm1_pos.ne']; ring
  have hp'_pos : 0 < p' := div_pos h2s_pos h2sm1_pos
  set A_p : ℝ := M_inf ^ (p' - 1) * M_1
  have hAp_pos : 0 < A_p := mul_pos (Real.rpow_pos_of_pos hMinf_pos _) hM1_pos
  have hH_Lp : ∫ α in (0 : ℝ)..1, ‖F α‖ ^ p' ≤ A_p := by
    have hpt : ∀ α : ℝ, ‖F α‖ ^ p' ≤ M_inf ^ (p' - 1) * ‖F α‖ := fun α => by
      by_cases h0 : ‖F α‖ = 0
      · rw [h0, Real.zero_rpow hp'_pos.ne', mul_zero]
      · have hpos : 0 < ‖F α‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hsp : ‖F α‖ ^ p' = ‖F α‖ ^ (p' - 1) * ‖F α‖ := by
          conv_rhs => arg 2; rw [← Real.rpow_one ‖F α‖]
          rw [← Real.rpow_add hpos]; congr 1; ring
        rw [hsp]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hsup α) (by rw [hp'_sub1]; positivity)) (norm_nonneg _)
    have hLp_int : IntervalIntegrable (fun α : ℝ => ‖F α‖ ^ p') volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine (integrable_const (M_inf ^ p')).mono'
        ((Real.continuous_rpow_const hp'_pos.le).comp_aestronglyMeasurable hH_meas.norm)
        (Filter.Eventually.of_forall fun α => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p')]
          exact Real.rpow_le_rpow (norm_nonneg _) (hsup α) hp'_pos.le)
    have hL1_int : IntervalIntegrable (fun α : ℝ => ‖F α‖) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine (integrable_const M_inf).mono' hH_meas.norm
        (Filter.Eventually.of_forall fun α => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hsup α)
    have hm := intervalIntegral.integral_mono_on zero_le_one hLp_int (hL1_int.const_mul _) (fun α _ => hpt α)
    rw [intervalIntegral.integral_const_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hL1 (Real.rpow_nonneg hMinf_pos.le _))
  have hhold := ts_assembly_holder hs1 hAp_pos hI_E_pos
    (fun α => ‖F α‖) (fun α => ‖E α‖) hH_meas.norm hE_cont.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) ⟨M_inf, hsup⟩ hH_Lp le_rfl
  have hmain := hsum_lower.trans hhold
  have hlhs_nn : (0 : ℝ) ≤ (D.card : ℝ) * (ϑ * (X : ℝ) / 24) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hϑ0.le hXpos.le) (by norm_num))
  have hpow := Real.rpow_le_rpow hlhs_nn hmain h2s_pos.le
  rw [Real.mul_rpow (Real.rpow_nonneg hAp_pos.le _) (Real.rpow_nonneg hI_E_pos.le _),
    ← Real.rpow_mul hAp_pos.le, ← Real.rpow_mul hI_E_pos.le,
    div_mul_cancel₀ _ h2s_pos.ne', one_div_mul_cancel h2s_pos.ne', Real.rpow_one] at hpow
  have hAp_pow : A_p ^ (2 * s' - 1) = M_inf * M_1 ^ N := by
    dsimp only [A_p]
    rw [Real.mul_rpow (Real.rpow_nonneg hMinf_pos.le _) hM1_pos.le,
      ← Real.rpow_mul hMinf_pos.le, hp'_sub1, one_div_mul_cancel h2sm1_pos.ne', Real.rpow_one,
      h2sm1, Real.rpow_natCast]
  rw [hAp_pow, h2s, Real.rpow_natCast, hI_eq] at hpow
  -- hpow : (card * (ϑ X / 24)) ^ (N+1) ≤ M_inf * M_1 ^ N * combEnergy
  set CE := combEnergy D (2 * s) with hCE
  rw [hN2, hNs, hN]
  set t : ℝ := ϑ * (X : ℝ) / 24 with ht
  have ht_pos : 0 < t := by positivity
  have hlogH_pow : Real.log (H : ℝ) ^ 2 ≤ Real.log (H : ℝ) ^ (N + 1) :=
    pow_le_pow_right₀ hlogH1 (by omega)
  have hkey : t ^ (N + 1) * ((24 : ℝ) ^ (N + 1) * C_sup * C_L1 ^ N * (1 / ϑ) ^ (N + 1) *
      Real.log (X : ℝ) ^ (N + 2) * Real.log (H : ℝ) ^ 2 * Real.sqrt (H : ℝ) * CE) = M_inf * M_1 ^ N * CE := by
    have h1 : t ^ (N + 1) * (24 : ℝ) ^ (N + 1) * (1 / ϑ) ^ (N + 1) = (X : ℝ) ^ (N + 1) := by
      rw [← mul_pow, ← mul_pow]; congr 1; rw [ht]; field_simp
    calc _ = (t ^ (N + 1) * (24 : ℝ) ^ (N + 1) * (1 / ϑ) ^ (N + 1)) * (C_sup * C_L1 ^ N *
          Real.log (X : ℝ) ^ (N + 2) * Real.log (H : ℝ) ^ 2 * Real.sqrt (H : ℝ) * CE) := by ring
      _ = _ := by rw [h1, hMinf, hM1]; ring
  rw [mul_pow, ← hkey] at hpow
  have hle := le_of_mul_le_mul_right (by linarith [hpow] : (D.card : ℝ) ^ (N + 1) * t ^ (N + 1) ≤
      ((24 : ℝ) ^ (N + 1) * C_sup * C_L1 ^ N * (1 / ϑ) ^ (N + 1) *
      Real.log (X : ℝ) ^ (N + 2) * Real.log (H : ℝ) ^ 2 * Real.sqrt (H : ℝ) * CE) * t ^ (N + 1))
    (pow_pos ht_pos _)
  refine hle.trans ?_
  have hX0 : 0 ≤ Real.log (X : ℝ) := by linarith
  have hnn : 0 ≤ (24 : ℝ) ^ (N + 1) * C_sup * C_L1 ^ N * (1 / ϑ) ^ (N + 1) * Real.log (X : ℝ) ^ (N + 2) := by
    positivity
  have := mul_le_mul_of_nonneg_left hlogH_pow hnn
  have := mul_le_mul_of_nonneg_right this (mul_nonneg hHsq hCE_nn)
  linarith


lemma ts_assembly_HS_bdd (X a q H Q : ℕ) (hH : 1 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α : ℝ, ‖HS X a q H Q α‖ ≤ B := by
  obtain ⟨B1, hB1, hB1'⟩ := ts_fourier_norm_GMS_le_const X a q Q
  obtain ⟨B2, hB2, hB2'⟩ := ts_fourier_norm_GS_le_const X a q
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  refine ⟨2 * (H : ℝ) * (B1 + B2) * |1 / (2 * (H : ℝ)) - -1 / (2 * (H : ℝ))|, by positivity,
    fun α => ?_⟩
  unfold HS
  refine intervalIntegral.norm_integral_le_of_norm_le_const (fun η _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (phiHat_nonneg H η)]
  exact mul_le_mul (phiHat_le H η) ((norm_sub_le _ _).trans (add_le_add (hB1' _) (hB2' _)))
    (norm_nonneg _) (by positivity)

lemma ts_assembly_HS_inte (X a q H Q : ℕ) (hH : 1 ≤ H) (k : ℝ) :
    IntervalIntegrable (fun α : ℝ => HS X a q H Q α * e (-(k * α))) volume 0 1 := by
  obtain ⟨B, _, hB'⟩ := ts_assembly_HS_bdd X a q H Q hH
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (integrable_const B).mono'
    ((ts_assembly_measHS X a q H Q hH).mul
      (continuous_e.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun α => ?_)
  show ‖HS X a q H Q α * e (-(k * α))‖ ≤ B
  rw [norm_mul, norm_e, mul_one]
  exact hB' α

lemma ts_assembly_HS_normint (X a q H Q : ℕ) (hH : 1 ≤ H) :
    IntervalIntegrable (fun α : ℝ => ‖HS X a q H Q α‖) volume 0 1 := by
  obtain ⟨B, _, hB'⟩ := ts_assembly_HS_bdd X a q H Q hH
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (integrable_const B).mono' (ts_assembly_measHS X a q H Q hH).norm
    (Filter.Eventually.of_forall fun α => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hB' α

lemma ts_assembly_measHSA (X a q H Q : ℕ) (hH : 1 ≤ H) :
    AEStronglyMeasurable (fun α : ℝ => HSA X a q H Q α) (volume.restrict (Set.Ioc 0 1)) := by
  unfold HSA
  refine aestronglyMeasurable_const.mul ?_
  have h : (fun α : ℝ => ∑ i ∈ Finset.range (X / 8), HS (X + i) a q H Q α) =
      ∑ i ∈ Finset.range (X / 8), (fun α : ℝ => HS (X + i) a q H Q α) := by
    ext α; simp
  rw [h]
  exact Finset.aestronglyMeasurable_sum _ fun i _ => ts_assembly_measHS (X + i) a q H Q hH

lemma ts_assembly_HSA_coeff (X a q H Q : ℕ) (hH : 1 ≤ H) (k : ℝ) :
    ∫ α in (0 : ℝ)..1, HSA X a q H Q α * e (-(k * α)) =
      ((1 / ((X / 8 : ℕ) : ℝ) : ℝ) : ℂ) *
        ∑ i ∈ Finset.range (X / 8), ∫ α in (0 : ℝ)..1, HS (X + i) a q H Q α * e (-(k * α)) := by
  have h1 : (fun α : ℝ => HSA X a q H Q α * e (-(k * α))) =
      (fun α : ℝ => ((1 / ((X / 8 : ℕ) : ℝ) : ℝ) : ℂ) *
        ∑ i ∈ Finset.range (X / 8), HS (X + i) a q H Q α * e (-(k * α))) := by
    ext α
    unfold HSA
    rw [mul_assoc, Finset.sum_mul]
  rw [h1, intervalIntegral.integral_const_mul,
    intervalIntegral_sum_finset _ (fun i α => HS (X + i) a q H Q α * e (-(k * α))) 0 1
      (fun i _ => ts_assembly_HS_inte (X + i) a q H Q hH k)]

lemma ts_assembly_HSA_L1 {C_L1 : ℝ} (hCL1_pos : 0 < C_L1)
    (hCL1 : ∀ X a q H Q : ℕ, 2 ≤ X → 1 ≤ q → 1 ≤ H → 1 ≤ Q → q * Q ≤ X →
      ∫ α in (0 : ℝ)..1, ‖HS X a q H Q α‖ ≤ C_L1 * (X : ℝ) * Real.log (X : ℝ))
    {X a q H Q : ℕ} (hX : 16 ≤ X) (hq : 1 ≤ q) (hH : 1 ≤ H) (hQ : 1 ≤ Q) (hqQ : q * Q ≤ X) :
    ∫ α in (0 : ℝ)..1, ‖HSA X a q H Q α‖ ≤ (4 * C_L1) * (X : ℝ) * Real.log (X : ℝ) := by
  set N : ℕ := X / 8 with hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hpt : ∀ α : ℝ, ‖HSA X a q H Q α‖ ≤
      (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, ‖HS (X + i) a q H Q α‖ := by
    intro α
    unfold HSA
    rw [← hN, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hint_sum : IntervalIntegrable (fun α : ℝ =>
      (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, ‖HS (X + i) a q H Q α‖) volume 0 1 := by
    refine IntervalIntegrable.const_mul ?_ _
    exact intervalIntegrable_sum_finset _ (fun i α => ‖HS (X + i) a q H Q α‖) 0 1
      (fun i _ => ts_assembly_HS_normint (X + i) a q H Q hH)
  have hint_HSA : IntervalIntegrable (fun α : ℝ => ‖HSA X a q H Q α‖) volume 0 1 := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint_sum ⊢
    refine hint_sum.mono' (ts_assembly_measHSA X a q H Q hH).norm
      (Filter.Eventually.of_forall fun α => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hpt α
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint_HSA hint_sum (fun α _ => hpt α)
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_sum_finset _ (fun i α => ‖HS (X + i) a q H Q α‖) 0 1
      (fun i _ => ts_assembly_HS_normint (X + i) a q H Q hH)]
  have hterm : ∀ i ∈ Finset.range N, ∫ α in (0 : ℝ)..1, ‖HS (X + i) a q H Q α‖ ≤
      (4 * C_L1) * (X : ℝ) * Real.log (X : ℝ) := by
    intro i hi
    have hiN : i < N := Finset.mem_range.1 hi
    have hXi : X + i ≤ 2 * X := by omega
    have hXir : ((X + i : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hXi
    have hXi0 : (X : ℝ) ≤ ((X + i : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_right X i)
    have hb := hCL1 (X + i) a q H Q (by omega) hq hH hQ (le_trans hqQ (Nat.le_add_right _ _))
    have hlogXi : Real.log ((X + i : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have h1 : Real.log ((X + i : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
        Real.log_le_log (by linarith) hXir
      have h2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
        Real.log_mul (by norm_num) hXpos.ne'
      have h3 : Real.log 2 ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ X by omega))
      linarith
    have hlogXi0 : 0 ≤ Real.log ((X + i : ℕ) : ℝ) :=
      Real.log_nonneg (by linarith [show (16 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX])
    refine hb.trans ?_
    calc C_L1 * ((X + i : ℕ) : ℝ) * Real.log ((X + i : ℕ) : ℝ)
        ≤ C_L1 * (2 * (X : ℝ)) * (2 * Real.log (X : ℝ)) := by gcongr
      _ = (4 * C_L1) * (X : ℝ) * Real.log (X : ℝ) := by ring
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- Two-sided comb energy inequality (one sign at a time).
REPAIRED: new hypothesis H <= 64 Q^4 (Q may not be too small compared with H). -/
theorem ts_ineq (s : ℕ) (hs : 1 ≤ s) : ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ X₀ : ℕ,
    ∀ (X a q H Q : ℕ) (ϑ σ : ℝ) (D : Finset ℤ),
    X₀ ≤ X → X ≤ 3 * a → 3 * a ≤ 2 * X → Even a → 2 ≤ q → Even q → 400 ≤ H →
    (2000 * (q : ℝ) * (H : ℝ)) * (Real.log (H : ℝ)) ^ 2 ≤ (X : ℝ) →
    (Real.log (X : ℝ)) ^ 8 ≤ (H : ℝ) → (H : ℝ) ^ 2 ≤ (X : ℝ) →
    1 ≤ Q → 16 * Q ^ 2 ≤ H → (H : ℝ) ≤ 64 * (Q : ℝ) ^ 4 →
    0 < ϑ → ϑ ≤ 1 → (H : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ϑ →
    K * (q : ℝ) ^ 2 * (Q : ℝ) ^ 4 * Real.log (X : ℝ) ≤ ϑ * (X : ℝ) ^ 2 →
    (σ = 1 ∨ σ = -1) →
    (∀ k ∈ D, -(H : ℤ) ≤ k ∧ k ≤ (H : ℤ)) →
    (∀ k ∈ D, ϑ * (((a : ℤ) + (q : ℤ) * k : ℤ) : ℝ) <
      σ * (KcSq.kR ((a : ℤ) + (q : ℤ) * k).toNat -
        (((a : ℤ) + (q : ℤ) * k : ℤ) : ℝ) * Strunc q Q ((a : ℤ) + (q : ℤ) * k).toNat)) →
    (D.card : ℝ) ^ (2 * s) ≤
      C * (1 / ϑ) ^ (2 * s) * (Real.log (X : ℝ)) ^ (2 * s + 1) * (Real.log (H : ℝ)) ^ (2 * s) *
        Real.sqrt (H : ℝ) * combEnergy D (2 * s) := by
  obtain ⟨C_sup, hCsup_pos, hCsup⟩ := hs_sup
  obtain ⟨C_L1, hCL1_pos, hCL1⟩ := hs_L1
  obtain ⟨C_m, hCm_pos, hCm⟩ := gms_main
  obtain ⟨C_k, hCk_pos, hCk⟩ := convX_kR
  refine ⟨(24 : ℝ) ^ (2 * s) * C_sup * (4 * C_L1) ^ (2 * s - 1), 100 * C_m, by positivity, by positivity,
    ⌈(50 * C_k + 10000) ^ 16⌉₊ + 2000, ?_⟩
  intro X a q H Q ϑ σ D hX0 hXa haX ha_even hq2 hq_even hH400 h2000 hlog8 hH2 hQ1 h16 h64 hϑ0 hϑ1 hϑH
    hK hσ hbox hD
  have hX2000 : 2000 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hq1 : 1 ≤ q := by omega
  have hH1 : 1 ≤ H := by omega
  have hlogH1 : 1 ≤ Real.log (H : ℝ) := by
    have h1 : Real.exp 1 ≤ (H : ℝ) := by
      have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH400
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hlogX1 : 1 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp 1 ≤ (X : ℝ) := by
      have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2000
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hqH : 2000 * q * H ≤ X := by
    have h0 : (0 : ℝ) ≤ 2000 * (q : ℝ) * (H : ℝ) := by positivity
    have h1 : (2000 * (q : ℝ) * (H : ℝ)) ≤ (2000 * (q : ℝ) * (H : ℝ)) * (Real.log (H : ℝ)) ^ 2 := by
      have : (1 : ℝ) ≤ (Real.log (H : ℝ)) ^ 2 := by nlinarith only [hlogH1]
      exact le_mul_of_one_le_right h0 this
    have h2 : (2000 * (q : ℝ) * (H : ℝ)) ≤ (X : ℝ) := h1.trans h2000
    exact_mod_cast h2
  have hQH : Q ≤ H := by nlinarith only [h16, hQ1]
  have hqHle : q ≤ q * H := Nat.le_mul_of_pos_right q (by omega)
  have hqH' : q * H ≤ X := by
    have h := hqH
    rw [mul_assoc] at h
    omega
  have hqX : q ≤ X := by omega
  have hqQ : q * Q ≤ X := by
    have : q * Q ≤ q * H := Nat.mul_le_mul_left q hQH
    omega
  set N : ℕ := X / 8 with hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  -- the lower bound at every end point X' = X + i
  have hpoint : ∀ i ∈ Finset.range N, ∀ k ∈ D, ϑ * (X : ℝ) / 24 ≤
      ((((-σ : ℝ)) : ℂ) * ∫ α in (0 : ℝ)..1, HS (X + i) a q H Q α * e (-((k : ℝ) * α))).re := by
    intro i hi k hk
    have hiN : i < N := Finset.mem_range.1 hi
    set X' : ℕ := X + i with hX'
    have hXX' : X ≤ X' := Nat.le_add_right X i
    have hX'2 : X' ≤ 2 * X := by omega
    have hX'r : (X : ℝ) ≤ (X' : ℝ) := by exact_mod_cast hXX'
    have hX'r2 : (X' : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hX'2
    have hX'pos : (0 : ℝ) < (X' : ℝ) := by linarith
    have hqH2 : 2000 * (q * H) ≤ X := by rw [← mul_assoc]; exact hqH
    have hA1 : X' + 4 * (q * H) ≤ 4 * a := by omega
    have hA2 : 4 * a + 4 * (q * H) ≤ 3 * X' := by omega
    have hlogX' : Real.log (X' : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have h1 : Real.log (X' : ℝ) ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log hX'pos hX'r2
      have h2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
        Real.log_mul (by norm_num) hXpos.ne'
      have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    obtain ⟨herr_k, herr_S⟩ := ts_assembly_scale hCk_pos (by omega) hH1 (hH2.trans hX'r) h16 hϑ0 hϑH hX'pos
    have herr_M : C_m * Real.log (X' : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ 4 / (X' : ℝ) ≤ ϑ * (X' : ℝ) / 50 := by
      rw [div_le_iff₀ hX'pos]
      have e1 : ϑ * (X' : ℝ) / 50 * (X' : ℝ) = ϑ * (X' : ℝ) ^ 2 / 50 := by ring
      rw [e1]
      have hX2 : ϑ * (X : ℝ) ^ 2 ≤ ϑ * (X' : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hXpos.le hX'r 2) hϑ0.le
      have hqQ0 : 0 ≤ C_m * (q : ℝ) ^ 2 * (Q : ℝ) ^ 4 := by positivity
      have h1 : C_m * Real.log (X' : ℝ) * (q : ℝ) ^ 2 * (Q : ℝ) ^ 4 ≤
          2 * (C_m * (q : ℝ) ^ 2 * (Q : ℝ) ^ 4 * Real.log (X : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hlogX' hqQ0
        linarith
      linarith only [h1, hK, hX2]
    have hp := ts_assembly_point2 hCm hCk (by omega) hq2 hq_even hH1 hQ1 (le_trans hqQ hXX')
      (le_trans hqH hXX') (le_trans hqX hXX') hA1 hA2 hϑ0 hσ
      (hbox k hk).1 (hbox k hk).2 herr_M herr_k herr_S (hD k hk)
    have : ϑ * (X : ℝ) / 24 ≤ ϑ * (X' : ℝ) / 24 := by
      have := mul_le_mul_of_nonneg_left hX'r hϑ0.le
      linarith
    exact this.trans hp
  have hk_lower : ∀ k ∈ D, ϑ * (X : ℝ) / 24 ≤
      ((((-σ : ℝ)) : ℂ) * ∫ α in (0 : ℝ)..1, HSA X a q H Q α * e (-((k : ℝ) * α))).re := by
    intro k hk
    rw [ts_assembly_HSA_coeff X a q H Q hH1 (k : ℝ), ← hN, ← mul_assoc,
      mul_comm (((-σ : ℝ)) : ℂ), mul_assoc, Finset.mul_sum, Complex.re_ofReal_mul, Complex.re_sum]
    have hsum : ∑ _i ∈ Finset.range N, ϑ * (X : ℝ) / 24 ≤
        ∑ i ∈ Finset.range N,
          ((((-σ : ℝ)) : ℂ) * ∫ α in (0 : ℝ)..1, HS (X + i) a q H Q α * e (-((k : ℝ) * α))).re :=
      Finset.sum_le_sum fun i hi => hpoint i hi k hk
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have h1 : ϑ * (X : ℝ) / 24 = (1 / (N : ℝ)) * ((N : ℝ) * (ϑ * (X : ℝ) / 24)) := by
      field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hsup := fun α => hCsup X a q H Q α hX2000 hq2 hH400 h2000 hlog8 hH2 hQ1 h16 h64
  have hL1 := ts_assembly_HSA_L1 (a := a) hCL1_pos hCL1 (by omega) hq1 hH1 hQ1 hqQ
  exact ts_assembly_finalF hs hCsup_pos (by positivity) hϑ0 hXpos hH1 hlogX1 hlogH1
    (fun α => HSA X a q H Q α) (ts_assembly_measHSA X a q H Q hH1) hsup hL1 hσ hk_lower

end KcHP
end
