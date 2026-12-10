import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.KcDeviationShortShiftsExistence.FareyErrorSup
import Conjectures.Goldbach.KcDeviationShortShiftsExistence.VmPart2
import Conjectures.Goldbach.KcDeviationShortShiftsExistence.SqCount

/-!
Short-shifts Goldbach existence along prime `d`-th power shifts `M ± 2 r^d`
with narrow prime gap `|p - q| ≤ M / (log M)^b₀` and `r^d ≤ M^(8/33 + ε)`.

Route: Under GRH (via `Main.LFunction_eq_zero_re`), apply the Farey major-arc /
comb-averaged Selberg-Gallagher `2s`-energy machine (`FareyErrorSup`,
`FareyMainTerm`) at cutoff `X = ⌊(5/8) M + (5/4) W⌋` with `W = M / (4 (log M)^b₀)`.
Because `tentW` is supported on `[1/5, 4/5]`, every contributing prime pair `(p, q)`
satisfies `p, q < (4/5) X ≤ M/2 + W`, which forces `|p - q| ≤ 2 W + 2 r^d ≤ M / (log M)^b₀`.
Taking `Y = (log M)^A` with `A` large depending on `d, b₀`, the `2s`-th moment
bounds (`SqCount` for `d = 2`, `VmPart2` for `d ≥ 3`) force fewer than half the
primes in `(Y, 2Y]` to be bad for either sign, yielding a common good prime `r`
with `r^d ≤ (2 Y)^d ≪ (log M)^(A d) ≤ M^(8/33 + ε)`.
-/

open Complex Real MeasureTheory Set Filter Finset
open SingleN2sMain SingleN2sSelberg
open scoped BigOperators

namespace KcSSE

private lemma sse_parseval (D : Finset ℤ) :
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

private lemma sse_jensen_rpow {s : ℝ} (hs : 1 ≤ s) (D : Finset ℤ) (hDpos : 1 ≤ D.card) :
    (D.card : ℝ) ^ s ≤ ∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ (2 * s) := by
  let E (α : ℝ) : ℂ := Finset.sum D (fun k => e ((k : ℝ) * α))
  have hE_cont : Continuous E :=
    continuous_sum_finset _ _ fun k _ => continuous_e.comp (continuous_const.mul continuous_id)
  have hD_posR : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hDpos
  have hparseval : ∫ α in (0 : ℝ)..1, ‖E α‖ ^ 2 = (D.card : ℝ) := sse_parseval D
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

private lemma sse_holder_rpow {s : ℝ} (hs : 1 ≤ s) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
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
    obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
    have hMgb : ∀ α ∈ Set.Icc (0 : ℝ) 1, g α ≤ Mg := fun α hα =>
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMg α hα)
    have hMgnn : 0 ≤ Mg := (hg_nn 0).trans (hMgb 0 ⟨le_rfl, zero_le_one⟩)
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine (integrable_const (M * Mg)).mono' (hf_meas.mul hg_cont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn α) (hg_nn α))]
    exact mul_le_mul (hM α) (hMgb α ⟨hα.1.le, hα.2⟩) (hg_nn α) hMnn
  have hfp_int : IntervalIntegrable (fun α : ℝ => (f α) ^ p) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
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

private lemma sse_aestronglyMeasurable_Herr (X a q H Q : ℕ) (hH : 1 ≤ H) :
    AEStronglyMeasurable (fun α : ℝ => H_err X a q H Q α) (volume.restrict (Set.Ioc 0 1)) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hD_meas : Measurable (fun β : ℝ => G_M X a q Q β - G X a q β) := by
    have hGM : Measurable (G_M X a q Q) := by
      have hbase : Measurable (G_M_base X a q Q) := by
        unfold G_M_base
        have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
            Measurable (fun x : ℝ => (L.map fun t => (Set.Ico t.2.2.1 t.2.2.2).indicator
              (fun y => M_arc X a q t.1 t.2.1 (y - (t.1 : ℝ) / (t.2.1 : ℝ))) x).sum) := by
          intro L
          induction L with
          | nil => simp
          | cons t ts ih =>
            simp only [List.map_cons, List.sum_cons]
            exact (((continuous_M_arc X a q t.1 t.2.1).comp (continuous_id.sub continuous_const)).measurable.indicator measurableSet_Ico).add ih
        exact haux (fareyArcs Q)
      unfold G_M
      exact hbase.comp (measurable_id.sub
        ((measurable_from_top : Measurable (fun n : ℤ => (n : ℝ))).comp
          (Int.measurable_floor.comp (measurable_id.add measurable_const))))
    exact hGM.sub (continuous_G X a q).measurable
  have hlo_le_hi : (-1 / (2 * (H : ℝ))) ≤ (1 / (2 * (H : ℝ))) := by
    have : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
    rw [neg_div]; linarith
  have hm2 : Measurable (Function.uncurry fun α η : ℝ =>
      ((phiHat H η : ℝ) : ℂ) * (G_M X a q Q (α - η) - G X a q (α - η))) :=
    ((Complex.continuous_ofReal.measurable.comp (phiHat_continuous H).measurable).comp measurable_snd).mul
      (hD_meas.comp (measurable_fst.sub measurable_snd))
  have hsm := hm2.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))))
  have heq : (fun α : ℝ => H_err X a q H Q α) =
      (fun α : ℝ => ∫ η in Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))),
        Function.uncurry (fun α η : ℝ => ((phiHat H η : ℝ) : ℂ) * (G_M X a q Q (α - η) - G X a q (α - η))) (α, η)) := by
    ext α; unfold H_err; dsimp only [Function.uncurry]; exact intervalIntegral.integral_of_le hlo_le_hi
  rw [heq]
  exact hsm.aestronglyMeasurable

/-- Lower bound on the tent self-convolution near the upper edge `(8/5) X - 2 W`. -/
lemma tentW_conv_lower_window {X n : ℕ} {W : ℝ}
    (hX : 2000 ≤ X) (hW16 : 16 ≤ W) (hWX : W ≤ (X : ℝ) / 10)
    (hn_lo : (8 / 5 : ℝ) * (X : ℝ) - (9 / 4 : ℝ) * W ≤ (n : ℝ))
    (hn_hi : (n : ℝ) ≤ (8 / 5 : ℝ) * (X : ℝ) - (7 / 4 : ℝ) * W) :
    W ^ 3 / (X : ℝ) ^ 2 ≤
      ∑ n₁ ∈ Finset.Icc 1 X,
        if n₁ ≤ n then tentW ((n₁ : ℝ) / (X : ℝ)) * tentW (((n - n₁ : ℕ) : ℝ) / (X : ℝ)) else 0 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hWpos : 0 < W := by linarith
  set a := ⌈(4 / 5 : ℝ) * (X : ℝ) - W⌉₊
  set b := ⌊(4 / 5 : ℝ) * (X : ℝ) - W / 2⌋₊
  have ha_ge : (4 / 5 : ℝ) * (X : ℝ) - W ≤ (a : ℝ) := Nat.le_ceil _
  have ha_lt : (a : ℝ) < (4 / 5 : ℝ) * (X : ℝ) - W + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hb_le : (b : ℝ) ≤ (4 / 5 : ℝ) * (X : ℝ) - W / 2 :=
    Nat.floor_le (by linarith)
  have hb_gt : (4 / 5 : ℝ) * (X : ℝ) - W / 2 - 1 < (b : ℝ) := by
    have := Nat.lt_floor_add_one ((4 / 5 : ℝ) * (X : ℝ) - W / 2)
    linarith
  have hab : a ≤ b := by
    have : (a : ℝ) ≤ (b : ℝ) := by linarith
    exact_mod_cast this
  have hsub : Finset.Icc a b ⊆ Finset.Icc 1 X := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by
      have : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have hm2R : (m : ℝ) ≤ (X : ℝ) := by
      have : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast hm2
      linarith
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hm1R, by exact_mod_cast hm2R⟩
  have hpt : ∀ m ∈ Finset.Icc a b,
      ((5 / 3 : ℝ) * W / (X : ℝ)) * ((5 / 2 : ℝ) * W / (X : ℝ)) ≤
        (if m ≤ n then tentW ((m : ℝ) / (X : ℝ)) * tentW (((n - m : ℕ) : ℝ) / (X : ℝ)) else 0) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    have hm_lo : (4 / 5 : ℝ) * (X : ℝ) - W ≤ (m : ℝ) := ha_ge.trans (by exact_mod_cast hm1)
    have hm_hi : (m : ℝ) ≤ (4 / 5 : ℝ) * (X : ℝ) - W / 2 := (Nat.cast_le.mpr hm2).trans hb_le
    have hmn : m ≤ n := by
      have : (m : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    rw [if_pos hmn]
    have ht1 : (5 / 3 : ℝ) * W / (X : ℝ) ≤ tentW ((m : ℝ) / (X : ℝ)) := by
      unfold tentW
      refine le_trans ?_ (le_max_right _ _)
      have hge : 1 / 2 ≤ (m : ℝ) / (X : ℝ) := by rw [le_div_iff₀ hXpos]; linarith
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      have h1 : (m : ℝ) / (X : ℝ) ≤ 4 / 5 - W / (2 * (X : ℝ)) := by
        rw [div_le_iff₀ hXpos]
        calc (m : ℝ) ≤ (4 / 5 : ℝ) * (X : ℝ) - W / 2 := hm_hi
          _ = (4 / 5 - W / (2 * (X : ℝ))) * (X : ℝ) := by field_simp [hXpos.ne']
      have h2 : (5 / 3 : ℝ) * W / (X : ℝ) = (10 / 3 : ℝ) * (W / (2 * (X : ℝ))) := by ring
      linarith
    have ht2 : (5 / 2 : ℝ) * W / (X : ℝ) ≤ tentW (((n - m : ℕ) : ℝ) / (X : ℝ)) := by
      have hsubR : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
      rw [hsubR]
      unfold tentW
      refine le_trans ?_ (le_max_right _ _)
      have hge : 1 / 2 ≤ ((n : ℝ) - (m : ℝ)) / (X : ℝ) := by rw [le_div_iff₀ hXpos]; linarith
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      have h1 : ((n : ℝ) - (m : ℝ)) / (X : ℝ) ≤ 4 / 5 - 3 * W / (4 * (X : ℝ)) := by
        rw [div_le_iff₀ hXpos]
        calc (n : ℝ) - (m : ℝ) ≤ (4 / 5 : ℝ) * (X : ℝ) - (3 / 4 : ℝ) * W := by linarith
          _ = (4 / 5 - 3 * W / (4 * (X : ℝ))) * (X : ℝ) := by field_simp [hXpos.ne']
      have h2 : (5 / 2 : ℝ) * W / (X : ℝ) = (10 / 3 : ℝ) * (3 * W / (4 * (X : ℝ))) := by ring
      linarith
    exact mul_le_mul ht1 ht2 (by positivity) (tentW_nonneg _)
  have hcard : W / 4 ≤ ((Finset.Icc a b).card : ℝ) := by
    rw [Nat.card_Icc]
    have hcast : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hcast]
    linarith
  calc W ^ 3 / (X : ℝ) ^ 2
      ≤ (W / 4) * (((5 / 3 : ℝ) * W / (X : ℝ)) * ((5 / 2 : ℝ) * W / (X : ℝ))) := by
        have h1 : (W / 4) * (((5 / 3 : ℝ) * W / (X : ℝ)) * ((5 / 2 : ℝ) * W / (X : ℝ))) =
            (25 / 24 : ℝ) * (W ^ 3 / (X : ℝ) ^ 2) := by ring
        rw [h1]
        have : 0 ≤ W ^ 3 / (X : ℝ) ^ 2 := by positivity
        linarith
    _ ≤ ((Finset.Icc a b).card : ℝ) * (((5 / 3 : ℝ) * W / (X : ℝ)) * ((5 / 2 : ℝ) * W / (X : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _m ∈ Finset.Icc a b, ((5 / 3 : ℝ) * W / (X : ℝ)) * ((5 / 2 : ℝ) * W / (X : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ Finset.Icc a b,
          if m ≤ n then tentW ((m : ℝ) / (X : ℝ)) * tentW (((n - m : ℕ) : ℝ) / (X : ℝ)) else 0 :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ n₁ ∈ Finset.Icc 1 X,
          if n₁ ≤ n then tentW ((n₁ : ℝ) / (X : ℝ)) * tentW (((n - n₁ : ℕ) : ℝ) / (X : ℝ)) else 0 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ?_
        split_ifs
        · exact mul_nonneg (tentW_nonneg _) (tentW_nonneg _)
        · exact le_rfl

/-- Windowed GRH `2s`-energy bound for missing pairs with both primes `< (4/5) X`. -/
lemma window_2s_energy_grh {C_sup C_pp s : ℝ} (hCsup_pos : 0 < C_sup) (hCpp_pos : 0 < C_pp) (hs : 1 ≤ s)
    (hCsup : ∀ (X a q H : ℕ) (α : ℝ), 2000 ≤ X → 2 ≤ q → 400 ≤ H → 2000 * q * H ≤ X →
      let Q := ⌊Real.sqrt (H : ℝ) / 4⌋₊
      ‖H_err X a q H Q α‖ ≤ C_sup * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2)
    (hCpp : ∀ X : ℕ, ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Prime n),
      ArithmeticFunction.vonMangoldt n ≤ C_pp * Real.sqrt (X : ℝ))
    {X a H : ℕ} {W : ℝ}
    (hX2000 : 2000 ≤ X) (ha_even : Even a) (hH400 : 400 ≤ H)
    (h4000 : 4000 * H ≤ X) (ha_lo : 4 * H ≤ a)
    (hW16 : 16 ≤ W) (hWX : W ≤ (X : ℝ) / 10)
    (hM_lo : (8 / 5 : ℝ) * (X : ℝ) - (17 / 8 : ℝ) * W ≤ (a : ℝ))
    (hM_hi : (a : ℝ) ≤ (8 / 5 : ℝ) * (X : ℝ) - (15 / 8 : ℝ) * W)
    (h2H_le : 2 * (H : ℝ) ≤ W / 8)
    (htail_small : 120 * ((2 : ℝ) * (H : ℝ) / 16) ^ 3 / (X : ℝ) ^ 2 ≤ (W ^ 3 / (X : ℝ) ^ 2) / 4)
    (hpp_small : 2 * C_pp * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤ (W ^ 3 / (X : ℝ) ^ 2) / 8)
    {D : Finset ℤ} (hD_box : ∀ k ∈ D, -(H : ℤ) ≤ k ∧ k ≤ (H : ℤ))
    (hD_no : ∀ k ∈ D, ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧
      (p₁ : ℤ) + (p₂ : ℤ) = (a : ℤ) + 2 * k ∧
      (p₁ : ℝ) < (4 / 5 : ℝ) * (X : ℝ) ∧ (p₂ : ℝ) < (4 / 5 : ℝ) * (X : ℝ)) :
    (D.card : ℝ) ^ (2 * s) ≤
      ((24 : ℝ) ^ (2 * s) * C_sup * (18 : ℝ) ^ (2 * s - 1)) *
        ((X : ℝ) / W) ^ (6 * s) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) *
        ∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ (2 * s) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hWpos : 0 < W := by linarith
  have hH1 : 1 ≤ H := by omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp 1 ≤ (X : ℝ) := by
      have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2000
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  let E (α : ℝ) : ℂ := Finset.sum D (fun k => e ((k : ℝ) * α))
  set I_E : ℝ := ∫ α in (0 : ℝ)..1, ‖E α‖ ^ (2 * s)
  have hI_E_nn : 0 ≤ I_E := intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  by_cases hD0 : D.card = 0
  · rw [hD0, Nat.cast_zero, Real.zero_rpow (by linarith : 2 * s ≠ 0)]
    positivity
  have hD1 : 1 ≤ D.card := Nat.pos_of_ne_zero hD0
  have hD_posR : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hD1
  have hJ : (D.card : ℝ) ^ s ≤ I_E := sse_jensen_rpow hs D hD1
  have hI_E_pos : 0 < I_E := lt_of_lt_of_le (Real.rpow_pos_of_pos hD_posR s) hJ
  set Q : ℕ := ⌊Real.sqrt (H : ℝ) / 4⌋₊
  have hsqrtH_ge20 : 20 ≤ Real.sqrt (H : ℝ) := by
    have h1 : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH400
    have h2 : Real.sqrt (400 : ℝ) = 20 := by rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h2]; exact Real.sqrt_le_sqrt h1
  have hQ1 : 1 ≤ Q := (show 1 ≤ 5 by omega).trans (Nat.le_floor (by linarith))
  have hqQ_leX : 2 * Q ≤ X := by
    have hQ_le : (Q : ℝ) ≤ Real.sqrt (H : ℝ) / 4 := Nat.floor_le (by positivity)
    have h1 : (Q : ℝ) ≤ (H : ℝ) := by
      have : Real.sqrt (H : ℝ) ≤ (H : ℝ) := by
        have h1' : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
        have := Real.sqrt_le_sqrt (show (H : ℝ) ≤ (H : ℝ) ^ 2 by nlinarith)
        rwa [Real.sqrt_sq hHpos.le] at this
      linarith
    have hQ_leH : Q ≤ H := by exact_mod_cast h1
    omega
  set W_low : ℝ := W ^ 3 / (X : ℝ) ^ 2
  have hWlow_pos : 0 < W_low := by positivity
  have hk_lower : ∀ k ∈ D,
      (1 / 24 : ℝ) * W_low ≤ (∫ α in (0 : ℝ)..1, H_err X a 2 H Q α * e (-((k : ℝ) * α))).re := by
    intro k hk
    have hbox := hD_box k hk
    have hpos_n : (0 : ℤ) ≤ (a : ℤ) + 2 * k := by
      have h1 : (4 : ℤ) * (H : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha_lo
      omega
    set n : ℕ := ((a : ℤ) + 2 * k).toNat
    have hn_eq : (n : ℤ) = (a : ℤ) + 2 * k := Int.toNat_of_nonneg hpos_n
    have hnR : (n : ℝ) = (a : ℝ) + 2 * (k : ℝ) := by exact_mod_cast hn_eq
    have hkR1 : -((H : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hbox.1
    have hkR2 : (k : ℝ) ≤ (H : ℝ) := by exact_mod_cast hbox.2
    have hn_lo : (8 / 5 : ℝ) * (X : ℝ) - (9 / 4 : ℝ) * W ≤ (n : ℝ) := by linarith
    have hn_hi : (n : ℝ) ≤ (8 / 5 : ℝ) * (X : ℝ) - (7 / 4 : ℝ) * W := by linarith
    have hI_low : W_low ≤ ∑ n₁ ∈ Finset.Icc 1 X,
        if n₁ ≤ ((a : ℤ) + (2 : ℕ) * k).toNat then
          tentW ((n₁ : ℝ) / (X : ℝ)) * tentW (((((a : ℤ) + (2 : ℕ) * k).toNat - n₁ : ℕ) : ℝ) / (X : ℝ))
        else 0 := by
      simpa only [Nat.cast_ofNat] using tentW_conv_lower_window hX2000 hW16 hWX hn_lo hn_hi
    have hno_n : ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = n ∧
        (p₁ : ℝ) < (4 / 5 : ℝ) * (X : ℝ) ∧ (p₂ : ℝ) < (4 / 5 : ℝ) * (X : ℝ) := by
      rintro ⟨p₁, p₂, hp₁, hp₂, hsum, hlt1, hlt2⟩
      exact hD_no k hk ⟨p₁, p₂, hp₁, hp₂, by omega, hlt1, hlt2⟩
    have hfour := integral_Herr_mul_e (X := X) (a := a) (q := 2) (H := H) (Q := Q) (by omega) hH1 (by exact_mod_cast hn_eq)
    rw [hfour, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re, Complex.ofReal_re]
    have hM := farey_main_term_lower_window hX2000 (by omega : 2 * 2 * H ≤ a) ha_even (by omega)
      (by decide : Even 2) hH400 hbox.1 hbox.2 W_low hWlow_pos hI_low (by simpa only [Nat.cast_ofNat] using htail_small)
    have hR := goldbachR_le_prime_power hCpp (by omega : 2 ≤ X) hno_n
    have hphi := phiPhys_ge_on_H hH1 hbox.1 hbox.2
    have hdiff : (1 / 8 : ℝ) * W_low ≤
        (∫ β in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)), G_M X a 2 Q β * e (-((k : ℝ) * β))).re -
          goldbachR X n := by linarith only [hM, hR, hpp_small]
    nlinarith only [hphi, hdiff, hWlow_pos]
  have hH_meas : AEStronglyMeasurable (fun α : ℝ => H_err X a 2 H Q α) (volume.restrict (Set.Ioc 0 1)) :=
    sse_aestronglyMeasurable_Herr X a 2 H Q hH1
  set M_inf : ℝ := C_sup * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2
  set M_1 : ℝ := 18 * (X : ℝ) * Real.log (X : ℝ)
  have hMinf_pos : 0 < M_inf := by positivity
  have hM1_pos : 0 < M_1 := by positivity
  have hH_sup : ∀ α : ℝ, ‖H_err X a 2 H Q α‖ ≤ M_inf := fun α =>
    hCsup X a 2 H α hX2000 (by omega) hH400 (by omega)
  have hH_L1 : ∫ α in (0 : ℝ)..1, ‖H_err X a 2 H Q α‖ ≤ M_1 :=
    integral_Herr_L1_le (by omega) (by omega) hH1 hQ1 hqQ_leX
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hH_int_e : ∀ k ∈ D, IntervalIntegrable (fun α : ℝ => H_err X a 2 H Q α * e (-((k : ℝ) * α))) volume 0 1 := by
    intro k _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (integrable_const M_inf).mono'
      (hH_meas.mul (continuous_e.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun α => by rw [norm_mul, norm_e, mul_one]; exact hH_sup α)
  have hE_cont : Continuous E :=
    continuous_sum_finset _ _ fun k _ => continuous_e.comp (continuous_const.mul continuous_id)
  have hsum_lower : (D.card : ℝ) * ((1 / 24 : ℝ) * W_low) ≤ ∫ α in (0 : ℝ)..1, ‖H_err X a 2 H Q α‖ * ‖E α‖ := by
    have h1 : (D.card : ℝ) * ((1 / 24 : ℝ) * W_low) ≤
        (∑ k ∈ D, ∫ α in (0 : ℝ)..1, H_err X a 2 H Q α * e (-((k : ℝ) * α))).re := by
      rw [Complex.re_sum]
      calc (D.card : ℝ) * ((1 / 24 : ℝ) * W_low)
          = ∑ _k ∈ D, (1 / 24 : ℝ) * W_low := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ D, (∫ α in (0 : ℝ)..1, H_err X a 2 H Q α * e (-((k : ℝ) * α))).re := Finset.sum_le_sum hk_lower
    have hsum_eq : ∑ k ∈ D, ∫ α in (0 : ℝ)..1, H_err X a 2 H Q α * e (-((k : ℝ) * α)) =
        ∫ α in (0 : ℝ)..1, H_err X a 2 H Q α * starRingEnd ℂ (E α) := by
      rw [← intervalIntegral_sum_finset _ _ 0 1 hH_int_e]
      refine intervalIntegral.integral_congr fun α _ => ?_
      dsimp only [E]; rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [← e_neg]
    rw [hsum_eq] at h1
    have h2 := h1.trans (Complex.re_le_norm _)
    have h3 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun α => H_err X a 2 H Q α * starRingEnd ℂ (E α)) zero_le_one
    have h4 : (∫ α in (0 : ℝ)..1, ‖H_err X a 2 H Q α * starRingEnd ℂ (E α)‖) =
        ∫ α in (0 : ℝ)..1, ‖H_err X a 2 H Q α‖ * ‖E α‖ :=
      intervalIntegral.integral_congr fun α _ => by rw [norm_mul, Complex.norm_conj]
    exact h2.trans (h3.trans_eq h4)
  set p' : ℝ := 2 * s / (2 * s - 1)
  have h2s_pos : 0 < 2 * s := by linarith
  have h2sm1_pos : 0 < 2 * s - 1 := by linarith
  have hp'_sub1 : p' - 1 = 1 / (2 * s - 1) := by dsimp only [p']; field_simp [h2sm1_pos.ne']; ring
  have hp'_pos : 0 < p' := div_pos h2s_pos h2sm1_pos
  set A_p : ℝ := M_inf ^ (p' - 1) * M_1
  have hAp_pos : 0 < A_p := mul_pos (Real.rpow_pos_of_pos hMinf_pos _) hM1_pos
  have hH_Lp : ∫ α in (0 : ℝ)..1, ‖H_err X a 2 H Q α‖ ^ p' ≤ A_p := by
    have hpt : ∀ α : ℝ, ‖H_err X a 2 H Q α‖ ^ p' ≤ M_inf ^ (p' - 1) * ‖H_err X a 2 H Q α‖ := fun α => by
      by_cases h0 : ‖H_err X a 2 H Q α‖ = 0
      · rw [h0, Real.zero_rpow hp'_pos.ne', mul_zero]
      · have hpos : 0 < ‖H_err X a 2 H Q α‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hsp : ‖H_err X a 2 H Q α‖ ^ p' = ‖H_err X a 2 H Q α‖ ^ (p' - 1) * ‖H_err X a 2 H Q α‖ := by
          conv_rhs => arg 2; rw [← Real.rpow_one ‖H_err X a 2 H Q α‖]
          rw [← Real.rpow_add hpos]; congr 1; ring
        rw [hsp]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hH_sup α) (by rw [hp'_sub1]; positivity)) (norm_nonneg _)
    have hLp_int : IntervalIntegrable (fun α : ℝ => ‖H_err X a 2 H Q α‖ ^ p') volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine (integrable_const (M_inf ^ p')).mono'
        ((Real.continuous_rpow_const hp'_pos.le).comp_aestronglyMeasurable hH_meas.norm)
        (Filter.Eventually.of_forall fun α => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p')]
          exact Real.rpow_le_rpow (norm_nonneg _) (hH_sup α) hp'_pos.le)
    have hL1_int : IntervalIntegrable (fun α : ℝ => ‖H_err X a 2 H Q α‖) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine (integrable_const M_inf).mono' hH_meas.norm
        (Filter.Eventually.of_forall fun α => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hH_sup α)
    have hm := intervalIntegral.integral_mono_on zero_le_one hLp_int (hL1_int.const_mul _) (fun α _ => hpt α)
    rw [intervalIntegral.integral_const_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hH_L1 (Real.rpow_nonneg hMinf_pos.le _))
  have hhold := sse_holder_rpow hs hAp_pos hI_E_pos
    (fun α => ‖H_err X a 2 H Q α‖) (fun α => ‖E α‖) hH_meas.norm hE_cont.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) ⟨M_inf, hH_sup⟩ hH_Lp le_rfl
  have hmain := hsum_lower.trans hhold
  have hpow := Real.rpow_le_rpow (by positivity) hmain h2s_pos.le
  rw [Real.mul_rpow (Nat.cast_nonneg D.card) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hAp_pos.le _) (Real.rpow_nonneg hI_E_pos.le _),
    ← Real.rpow_mul hAp_pos.le, ← Real.rpow_mul hI_E_pos.le,
    div_mul_cancel₀ _ h2s_pos.ne', one_div_mul_cancel h2s_pos.ne', Real.rpow_one] at hpow
  have hAp_pow : A_p ^ (2 * s - 1) =
      C_sup * (18 : ℝ) ^ (2 * s - 1) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) * (X : ℝ) ^ (2 * s) := by
    dsimp only [A_p]
    rw [Real.mul_rpow (Real.rpow_nonneg hMinf_pos.le _) hM1_pos.le,
      ← Real.rpow_mul hMinf_pos.le, hp'_sub1, one_div_mul_cancel h2sm1_pos.ne', Real.rpow_one]
    dsimp only [M_inf, M_1]
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 18 * (X : ℝ)) (by linarith),
      Real.mul_rpow (by norm_num) hXpos.le]
    have hX_comb : (X : ℝ) * (X : ℝ) ^ (2 * s - 1) = (X : ℝ) ^ (2 * s) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (X : ℝ)]
      rw [← Real.rpow_add hXpos]; congr 1; ring
    have hL_comb : (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (2 * s - 1) = (Real.log (X : ℝ)) ^ (2 * s + 1) := by
      rw [← Real.rpow_two (Real.log (X : ℝ)), ← Real.rpow_add (by linarith)]; congr 1; ring
    calc C_sup * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 *
          ((18 : ℝ) ^ (2 * s - 1) * (X : ℝ) ^ (2 * s - 1) * (Real.log (X : ℝ)) ^ (2 * s - 1))
        = C_sup * (18 : ℝ) ^ (2 * s - 1) * ((Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (2 * s - 1)) *
            Real.sqrt (H : ℝ) * ((X : ℝ) * (X : ℝ) ^ (2 * s - 1)) := by ring
      _ = C_sup * (18 : ℝ) ^ (2 * s - 1) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) * (X : ℝ) ^ (2 * s) := by
          rw [hL_comb, hX_comb]
  rw [hAp_pow] at hpow
  have hden_pos : 0 < ((1 / 24 : ℝ) * W_low) ^ (2 * s) := Real.rpow_pos_of_pos (by positivity) _
  have hdiv : (D.card : ℝ) ^ (2 * s) ≤
      (C_sup * (18 : ℝ) ^ (2 * s - 1) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) *
        (X : ℝ) ^ (2 * s) * I_E) / ((1 / 24 : ℝ) * W_low) ^ (2 * s) :=
    (le_div_iff₀ hden_pos).mpr hpow
  refine hdiv.trans_eq ?_
  have hratio : (X : ℝ) / ((1 / 24 : ℝ) * W_low) = 24 * ((X : ℝ) / W) ^ (3 : ℕ) := by
    dsimp only [W_low]; field_simp [hXpos.ne', hWpos.ne']
  have hpow_ratio : (X : ℝ) ^ (2 * s) / ((1 / 24 : ℝ) * W_low) ^ (2 * s) =
      (24 : ℝ) ^ (2 * s) * ((X : ℝ) / W) ^ (6 * s) := by
    rw [← Real.div_rpow hXpos.le (by positivity), hratio,
      Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast ((X : ℝ) / W) 3, ← Real.rpow_mul (by positivity)]
    congr 2; push_cast; ring
  calc (C_sup * (18 : ℝ) ^ (2 * s - 1) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) *
          (X : ℝ) ^ (2 * s) * I_E) / ((1 / 24 : ℝ) * W_low) ^ (2 * s)
      = C_sup * (18 : ℝ) ^ (2 * s - 1) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) * I_E *
          ((X : ℝ) ^ (2 * s) / ((1 / 24 : ℝ) * W_low) ^ (2 * s)) := by ring
    _ = C_sup * (18 : ℝ) ^ (2 * s - 1) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) * I_E *
          ((24 : ℝ) ^ (2 * s) * ((X : ℝ) / W) ^ (6 * s)) := by rw [hpow_ratio]
    _ = _ := by ring

/-- Unified `2s`-th moment bound for `d`-th powers for ALL `d ≥ 2` (`d = 2` via `SqCount`, `d ≥ 3` via `VmPart2`). -/
lemma moment_bound_all_d (d : ℕ) (hd : 2 ≤ d) :
    ∃ s : ℕ, 2 ≤ s ∧ d ≤ 2 * s ∧ ∀ u : ℝ, 0 < u → ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 m →
        PrimePowerShift.moment A d (2 * s) ≤ C * (m : ℝ) ^ (((2 * s : ℕ) : ℝ) - (d : ℝ) + u) := by
  by_cases hd2 : d = 2
  · subst hd2
    refine ⟨2, le_rfl, by omega, fun u hu => ?_⟩
    obtain ⟨C, hC, hsq⟩ := KcSq.square_energy_bound (δ := u) hu
    refine ⟨C, hC, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with m hm A hA
    have h4 : PrimePowerShift.moment A 2 4 = (KcSq.addEnergy (A.image (fun x : ℕ => 2 * x ^ 2)) : ℝ) := by
      unfold PrimePowerShift.moment
      set S : Finset ℤ := PrimePowerShift.shifts A 2
      have hceq :
          (((∫ α in (0 : ℝ)..1, ‖∑ k ∈ S, Complex.exp (((2 * Real.pi * (k : ℝ) * α : ℝ) : ℂ) * Complex.I)‖ ^ 4 : ℝ) : ℂ)) =
          ((KcSq.addEnergy (A.image (fun x : ℕ => 2 * x ^ 2)) : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
        have hpt : ∀ α : ℝ,
            ((‖∑ k ∈ S, Complex.exp (((2 * Real.pi * (k : ℝ) * α : ℝ) : ℂ) * Complex.I)‖ ^ 4 : ℝ) : ℂ) =
            ∑ k₁ ∈ S, ∑ k₂ ∈ S, ∑ k₃ ∈ S, ∑ k₄ ∈ S, e (((k₁ + k₂ - k₃ - k₄ : ℤ) : ℝ) * α) := by
          intro α
          have hnorm4 : ((‖∑ k ∈ S, e ((k : ℝ) * α)‖ ^ 4 : ℝ) : ℂ) =
              (∑ k ∈ S, e ((k : ℝ) * α)) * (∑ k ∈ S, e ((k : ℝ) * α)) *
              (starRingEnd ℂ (∑ k ∈ S, e ((k : ℝ) * α)) * starRingEnd ℂ (∑ k ∈ S, e ((k : ℝ) * α))) := by
            have h2 := Complex.mul_conj' (∑ k ∈ S, e ((k : ℝ) * α))
            have hsq : ((((‖∑ k ∈ S, e ((k : ℝ) * α)‖ : ℝ) : ℂ) ^ 2)) ^ 2 =
                ((‖∑ k ∈ S, e ((k : ℝ) * α)‖ ^ 4 : ℝ) : ℂ) := by
              push_cast; ring
            rw [← hsq, ← h2]; ring
          have hsum_eq : (∑ k ∈ S, Complex.exp (((2 * Real.pi * (k : ℝ) * α : ℝ) : ℂ) * Complex.I)) =
              ∑ k ∈ S, e ((k : ℝ) * α) := by
            refine Finset.sum_congr rfl fun k _ => by unfold e; congr 1; push_cast; ring
          rw [hsum_eq, hnorm4, map_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₃ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₄ _ => ?_
          rw [← e_neg, ← e_neg, ← e_add, ← e_add, ← e_add]
          congr 1; push_cast; ring
        simp_rw [hpt]
        have hcont4 : ∀ k₁ k₂ k₃ : ℤ,
            Continuous (fun α : ℝ => ∑ k₄ ∈ S, e (((k₁ + k₂ - k₃ - k₄ : ℤ) : ℝ) * α)) :=
          fun _ _ _ => continuous_sum_finset _ _ fun _ _ => continuous_e.comp (continuous_const.mul continuous_id)
        have hcont3 : ∀ k₁ k₂ : ℤ,
            Continuous (fun α : ℝ => ∑ k₃ ∈ S, ∑ k₄ ∈ S, e (((k₁ + k₂ - k₃ - k₄ : ℤ) : ℝ) * α)) :=
          fun _ _ => continuous_sum_finset _ _ fun k₃ _ => hcont4 _ _ k₃
        have hcont2 : ∀ k₁ : ℤ,
            Continuous (fun α : ℝ => ∑ k₂ ∈ S, ∑ k₃ ∈ S, ∑ k₄ ∈ S, e (((k₁ + k₂ - k₃ - k₄ : ℤ) : ℝ) * α)) :=
          fun _ => continuous_sum_finset _ _ fun k₂ _ => hcont3 _ k₂
        have hint : ∀ k₁ k₂ k₃ k₄ : ℤ,
            IntervalIntegrable (fun α : ℝ => e (((k₁ + k₂ - k₃ - k₄ : ℤ) : ℝ) * α)) volume 0 1 :=
          fun _ _ _ _ => (continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
        rw [intervalIntegral_sum_finset _ _ 0 1 fun k₁ _ => (hcont2 k₁).intervalIntegrable 0 1]
        have hstep : ∑ k₁ ∈ S, ∫ α in (0 : ℝ)..1, ∑ k₂ ∈ S, ∑ k₃ ∈ S, ∑ k₄ ∈ S,
              e (((k₁ + k₂ - k₃ - k₄ : ℤ) : ℝ) * α) =
            ∑ k₁ ∈ S, ∑ k₂ ∈ S, ∑ k₃ ∈ S, ∑ k₄ ∈ S, if k₁ + k₂ = k₃ + k₄ then (1 : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [intervalIntegral_sum_finset _ _ 0 1 fun k₂ _ => (hcont3 k₁ k₂).intervalIntegrable 0 1]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          rw [intervalIntegral_sum_finset _ _ 0 1 fun k₃ _ => (hcont4 k₁ k₂ k₃).intervalIntegrable 0 1]
          refine Finset.sum_congr rfl fun k₃ _ => ?_
          rw [intervalIntegral_sum_finset _ _ 0 1 fun k₄ _ => hint k₁ k₂ k₃ k₄]
          refine Finset.sum_congr rfl fun k₄ _ => ?_
          rw [integral_e_int]
          have hiff : k₁ + k₂ - k₃ - k₄ = 0 ↔ k₁ + k₂ = k₃ + k₄ := by omega
          by_cases h : k₁ + k₂ = k₃ + k₄
          · rw [if_pos (hiff.mpr h), if_pos h]
          · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
        rw [hstep]
        -- Relate the 4-fold sum over S = A.image (-·^2) to KcSq.addEnergy (A.image (2*·^2))
        set T : Finset ℕ := A.image (fun x : ℕ => 2 * x ^ 2)
        have hsum_card : (∑ k₁ ∈ S, ∑ k₂ ∈ S, ∑ k₃ ∈ S, ∑ k₄ ∈ S, if k₁ + k₂ = k₃ + k₄ then (1 : ℂ) else 0) =
            ((((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℂ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          simp only [Finset.sum_product, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [hsum_card]
        norm_cast
        unfold KcSq.addEnergy
        refine Finset.card_bij
          (fun q _ => ((2 * (-q.1.1).toNat, 2 * (-q.1.2).toNat), (2 * (-q.2.1).toNat, 2 * (-q.2.2).toNat)))
          (fun q hq => ?_) (fun q₁ hq₁ q₂ hq₂ heq => ?_) (fun r hr => ?_)
        · rcases q with ⟨⟨a, b⟩, ⟨c, d'⟩⟩
          simp only [Finset.mem_filter, Finset.mem_product, S, T, PrimePowerShift.shifts, Finset.mem_image] at hq ⊢
          rcases hq with ⟨⟨⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩, ⟨⟨x₃, hx₃, rfl⟩, ⟨x₄, hx₄, rfl⟩⟩⟩, hsum⟩
          refine ⟨⟨⟨⟨x₁, hx₁, ?_⟩, ⟨x₂, hx₂, ?_⟩⟩, ⟨⟨x₃, hx₃, ?_⟩, ⟨x₄, hx₄, ?_⟩⟩⟩, ?_⟩ <;>
            simp only [neg_neg, Int.toNat_natCast] <;> omega
        · rcases q₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
          rcases q₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
          simp only [Finset.mem_filter, Finset.mem_product, S, PrimePowerShift.shifts, Finset.mem_image] at hq₁ hq₂
          rcases hq₁ with ⟨⟨⟨⟨x₁, _, rfl⟩, ⟨x₂, _, rfl⟩⟩, ⟨⟨x₃, _, rfl⟩, ⟨x₄, _, rfl⟩⟩⟩, _⟩
          rcases hq₂ with ⟨⟨⟨⟨y₁, _, rfl⟩, ⟨y₂, _, rfl⟩⟩, ⟨⟨y₃, _, rfl⟩, ⟨y₄, _, rfl⟩⟩⟩, _⟩
          simp only [neg_neg, Int.toNat_natCast, Prod.mk.injEq] at heq ⊢
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega
        · rcases r with ⟨⟨a, b⟩, ⟨c, d'⟩⟩
          simp only [Finset.mem_filter, Finset.mem_product, T, Finset.mem_image] at hr
          rcases hr with ⟨⟨⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩, ⟨⟨x₃, hx₃, rfl⟩, ⟨x₄, hx₄, rfl⟩⟩⟩, hsum⟩
          refine ⟨((-((x₁ ^ 2 : ℕ) : ℤ), -((x₂ ^ 2 : ℕ) : ℤ)), (-((x₃ ^ 2 : ℕ) : ℤ), -((x₄ ^ 2 : ℕ) : ℤ))), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_product, S, PrimePowerShift.shifts, Finset.mem_image]
            exact ⟨⟨⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩, ⟨⟨x₃, hx₃, rfl⟩, ⟨x₄, hx₄, rfl⟩⟩⟩, by omega⟩
          · simp only [neg_neg, Int.toNat_natCast]
      have hre := congrArg Complex.re hceq
      simpa using hre
    rw [h4]
    have hcard_le : (A.card : ℝ) ≤ (m : ℝ) := by
      have h1 := Finset.card_le_card hA
      rw [Nat.card_Icc] at h1
      exact_mod_cast (show A.card ≤ m by omega)
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    calc (KcSq.addEnergy (A.image (fun x : ℕ => 2 * x ^ 2)) : ℝ)
        ≤ C * (m : ℝ) ^ u * (A.card : ℝ) ^ 2 := hsq m A hm hA
      _ ≤ C * (m : ℝ) ^ u * (m : ℝ) ^ 2 := by
          gcongr
      _ = C * (m : ℝ) ^ (((4 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) + u) := by
          rw [show ((4 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) + u = (2 : ℝ) + u by norm_num,
            Real.rpow_add hmpos, Real.rpow_two]; ring
  · have hd3 : 3 ≤ d := by omega
    have hhalf_ge : 2 ≤ PrimePowerShift.half d := by
      unfold PrimePowerShift.half
      split_ifs
      · omega
      · omega
      · have : 4 ≤ d * (d + 1) := by nlinarith
        omega
    have hhalf_ge_d : d ≤ 2 * PrimePowerShift.half d := by
      unfold PrimePowerShift.half
      split_ifs
      · omega
      · omega
      · have : d ≤ d * (d + 1) := Nat.le_mul_of_pos_right d (by omega)
        have hev : Even (d * (d + 1)) := Nat.even_mul_succ_self d
        rcases hev with ⟨k, hk⟩
        omega
    refine ⟨PrimePowerShift.half d, hhalf_ge, hhalf_ge_d, ?_⟩
    exact PrimePowerVM.all_moment_bounds PrimePowerVM.critical_all d hd3

/-- Standard asymptotic helper: `c ≤ x ^ α` eventually for `α > 0`. -/
private lemma eventually_const_le_rpow (c : ℝ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ x : ℝ in atTop, c ≤ x ^ α :=
  (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop c)

/-- Standard asymptotic helper: `c * (log x) ^ p ≤ x ^ α` eventually for any `p : ℝ` and `α > 0`. -/
private lemma eventually_log_rpow_le_rpow (c p : ℝ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ x : ℝ in atTop, c * (Real.log x) ^ p ≤ x ^ α := by
  have hc : 0 < max c 1 := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
  have hlo := (isLittleO_log_rpow_rpow_atTop p hα).bound (c := 1 / max c 1) (by positivity)
  filter_upwards [hlo, eventually_ge_atTop (Real.exp 1)] with x hx hx_e
  have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hx_e
  have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr hx_e
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
  have h1 : max c 1 * (Real.log x) ^ p ≤ x ^ α := by
    have hmul := mul_le_mul_of_nonneg_left hx hc.le
    rwa [← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at hmul
  exact (mul_le_mul_of_nonneg_right (le_max_left c 1) (Real.rpow_nonneg (by linarith) _)).trans h1

/-- Standard asymptotic helper: `c * (log x + 1) ^ k ≤ x ^ α` eventually. -/
private lemma eventually_log_pow_le_rpow (c : ℝ) (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ x : ℝ in atTop, c * (Real.log x + 1) ^ k ≤ x ^ α := by
  filter_upwards [eventually_log_rpow_le_rpow (max c 1 * (2 : ℝ) ^ k) (k : ℝ) hα,
      eventually_ge_atTop (Real.exp 1)] with x hx hx_e
  have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hx_e
  have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr hx_e
  have hlog2 : Real.log x + 1 ≤ 2 * Real.log x := by linarith
  rw [Real.rpow_natCast] at hx
  calc c * (Real.log x + 1) ^ k
      ≤ max c 1 * (Real.log x + 1) ^ k := mul_le_mul_of_nonneg_right (le_max_left c 1) (pow_nonneg (by linarith) k)
    _ ≤ max c 1 * (2 * Real.log x) ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlog2 k) (by linarith [le_max_right c 1])
    _ = max c 1 * (2 : ℝ) ^ k * (Real.log x) ^ k := by rw [mul_pow]; ring
    _ ≤ x ^ α := hx

/-- Primes in `(Y, 2Y]`. -/
noncomputable def prsY (Y : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (2 * Y))).filter (fun r : ℕ => Y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y ∧ Nat.Prime r)

/-- Lower bound on the number of primes in `(Y, 2Y]` from `GrhProgressionError`. -/
lemma prsY_card_lower_bound :
    ∃ Y₀ : ℝ, 4 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → Y / (2 * Real.log (2 * Y)) ≤ ((prsY Y).card : ℝ) := by
  obtain ⟨Cg, hCg, hGrh⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  have ev_Y : ∀ᶠ Y : ℝ in atTop,
      4 ≤ Y ∧
      16 * (Cg + 2) * (Real.log Y + 1) ^ 2 ≤ Y ^ (1 / 4 : ℝ) ∧
      (4 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
    filter_upwards
      [eventually_ge_atTop (4 : ℝ),
       eventually_log_pow_le_rpow (16 * (Cg + 2)) 2 (by norm_num : (0 : ℝ) < 1 / 4),
       eventually_const_le_rpow 4 (by norm_num : (0 : ℝ) < 1 / 4)]
      with Y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨Y1, hY1⟩ := Filter.eventually_atTop.mp ev_Y
  refine ⟨max Y1 4, le_max_right _ _, fun Y hY => ?_⟩
  obtain ⟨hY4, hlogY, hY14⟩ := hY1 Y (le_trans (le_max_left _ _) hY)
  have hYpos : 0 < Y := by linarith
  have hY1' : 1 ≤ Y := by linarith
  set X₁ : ℕ := ⌊Y⌋₊
  set X₂ : ℕ := ⌊2 * Y⌋₊
  have hX1_ge : 2 ≤ X₁ := Nat.le_floor (by push_cast; linarith)
  have hX2_ge : 2 ≤ X₂ := Nat.le_floor (by push_cast; linarith)
  have hX1_le_X2 : X₁ ≤ X₂ := Nat.floor_mono (by linarith)
  have htheta_err : ∀ X : ℕ, 2 ≤ X →
      |(∑ k ∈ Finset.range (X + 1), KcSq.kW k) - (X : ℝ)| ≤
        (Cg + 2) * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
    intro X hX
    have hX1r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    have hX2r : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hg := hGrh 1 1 X one_pos (Nat.coprime_one_left 1) hX
    simp only [Nat.mod_one, Finset.filter_true, Nat.totient_one, Nat.cast_one, div_one, mul_one] at hg
    have hpp := KcSq.primepower_np_sum X
    have hpp_le := Chebyshev.psi_sub_theta_le hX1r
    have hpp_nn : 0 ≤ ∑ k ∈ Finset.range (X + 1), (ArithmeticFunction.vonMangoldt k - KcSq.kW k) :=
      Finset.sum_nonneg fun k _ => sub_nonneg.mpr (KcSq.primepower_kW_le k)
    have hsplit : (∑ k ∈ Finset.range (X + 1), KcSq.kW k) - (X : ℝ) =
        ((∑ k ∈ Finset.range (X + 1), ArithmeticFunction.vonMangoldt k) - (X : ℝ)) -
        (∑ k ∈ Finset.range (X + 1), (ArithmeticFunction.vonMangoldt k - KcSq.kW k)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hsplit]
    have hlog_ge1 : 1 ≤ Real.log (2 * (X : ℝ)) := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
    have hlogX_le : Real.log (X : ℝ) ≤ (Real.log (2 * (X : ℝ))) ^ 2 := by
      have h1 : Real.log (X : ℝ) ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log (by linarith) (by linarith)
      nlinarith
    have h2 : |∑ k ∈ Finset.range (X + 1), (ArithmeticFunction.vonMangoldt k - KcSq.kW k)| ≤
        2 * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
      rw [abs_of_nonneg hpp_nn, hpp]
      exact hpp_le.trans (mul_le_mul_of_nonneg_left hlogX_le (by positivity))
    calc _ ≤ |(∑ k ∈ Finset.range (X + 1), ArithmeticFunction.vonMangoldt k) - (X : ℝ)| +
          |∑ k ∈ Finset.range (X + 1), (ArithmeticFunction.vonMangoldt k - KcSq.kW k)| := abs_sub _ _
      _ ≤ Cg * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 +
          2 * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := add_le_add hg h2
      _ = (Cg + 2) * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by ring
  have he1 := htheta_err X₁ hX1_ge
  have he2 := htheta_err X₂ hX2_ge
  have hdiff_eq : (∑ k ∈ Finset.range (X₂ + 1), KcSq.kW k) - (∑ k ∈ Finset.range (X₁ + 1), KcSq.kW k) =
      ∑ p ∈ prsY Y, Real.log (p : ℝ) := by
    have hsub : Finset.range (X₁ + 1) ⊆ Finset.range (X₂ + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    have hfilt_eq : ((Finset.range (X₂ + 1) \ Finset.range (X₁ + 1)).filter Nat.Prime) = prsY Y := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range, prsY, Finset.mem_Icc]
      constructor
      · intro ⟨⟨h2, h1⟩, hpr⟩
        have hr1 : 1 ≤ r := hpr.one_lt.le
        have hr2 : r ≤ X₂ := by omega
        have hrX1 : X₁ < r := by omega
        have hYlt : Y < (r : ℝ) := (Nat.floor_lt hYpos.le).mp hrX1
        have hr2Y : (r : ℝ) ≤ 2 * Y := (Nat.cast_le.mpr hr2).trans (Nat.floor_le (by positivity))
        exact ⟨⟨hr1, hr2⟩, hYlt, hr2Y, hpr⟩
      · intro ⟨⟨_, hr2⟩, hYlt, _, hpr⟩
        have hrX1 : X₁ < r := (Nat.floor_lt hYpos.le).mpr hYlt
        exact ⟨⟨by omega, by omega⟩, hpr⟩
    calc ∑ k ∈ Finset.range (X₂ + 1) \ Finset.range (X₁ + 1), KcSq.kW k
        = ∑ k ∈ (Finset.range (X₂ + 1) \ Finset.range (X₁ + 1)).filter Nat.Prime, Real.log (k : ℝ) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => rfl
      _ = ∑ p ∈ prsY Y, Real.log (p : ℝ) := by rw [hfilt_eq]
  have hup : ∑ p ∈ prsY Y, Real.log (p : ℝ) ≤ ((prsY Y).card : ℝ) * Real.log (2 * Y) := by
    calc ∑ p ∈ prsY Y, Real.log (p : ℝ)
        ≤ ∑ _p ∈ prsY Y, Real.log (2 * Y) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have h := (Finset.mem_filter.mp hp).2
          exact Real.log_le_log (by exact_mod_cast h.2.2.pos) h.2.1
      _ = ((prsY Y).card : ℝ) * Real.log (2 * Y) := by simp
  have hX1_le : (X₁ : ℝ) ≤ Y := Nat.floor_le hYpos.le
  have hX2_le : (X₂ : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
  have hX2_gt : 2 * Y - 1 < (X₂ : ℝ) := by have := Nat.lt_floor_add_one (2 * Y); linarith
  have hX_err_le : ∀ X : ℕ, 2 ≤ X → (X : ℝ) ≤ 2 * Y →
      (Cg + 2) * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 ≤ Y / 8 := by
    intro X hX hX2Y
    have hsq : Real.sqrt (X : ℝ) ≤ 2 * Y ^ (1 / 2 : ℝ) := by
      calc Real.sqrt (X : ℝ) ≤ Real.sqrt (4 * Y) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt Y := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
        _ = 2 * Y ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
    have hlog4 : Real.log (2 * (X : ℝ)) ≤ 2 * (Real.log Y + 1) := by
      have h1 : Real.log (2 * (X : ℝ)) ≤ Real.log (4 * Y) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * X)) (by linarith)
      have h2 : Real.log (4 * Y) = Real.log 4 + Real.log Y := Real.log_mul (by norm_num) hYpos.ne'
      have h4 : Real.log 4 ≤ 2 := by
        have h4e : (4 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (1 : ℝ)
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr h4e
      linarith [Real.log_nonneg hY1']
    have hlog0 : 0 ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * X))
    calc (Cg + 2) * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2
        ≤ (Cg + 2) * (2 * Y ^ (1 / 2 : ℝ)) * (2 * (Real.log Y + 1)) ^ 2 := by gcongr
      _ = (16 * (Cg + 2) * (Real.log Y + 1) ^ 2) * Y ^ (1 / 2 : ℝ) / 2 := by ring
      _ ≤ Y ^ (1 / 4 : ℝ) * Y ^ (1 / 2 : ℝ) / 2 := by gcongr
      _ = Y ^ (3 / 4 : ℝ) / 2 := by rw [← Real.rpow_add hYpos]; congr 2; norm_num
      _ ≤ Y / 8 := by
          have hmul : Y ^ (3 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) = Y := by
            rw [← Real.rpow_add hYpos]; norm_num
          nlinarith [mul_le_mul_of_nonneg_left hY14 (show 0 ≤ Y ^ (3 / 4 : ℝ) by positivity)]
  have hb1 := (abs_le.mp (he1.trans (hX_err_le X₁ hX1_ge (by linarith)))).2
  have hb2 := (abs_le.mp (he2.trans (hX_err_le X₂ hX2_ge hX2_le))).1
  have hlow : Y / 2 ≤ ∑ p ∈ prsY Y, Real.log (p : ℝ) := by rw [← hdiff_eq]; linarith
  have hlog2Y_pos : 0 < Real.log (2 * Y) := Real.log_pos (by linarith)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hlow, hup]

/-- The `+r^d` exponential sum has the same `2s`-th moment as `PrimePowerShift.moment`. -/
lemma moment_pos_shifts_eq (A : Finset ℕ) (d k : ℕ) :
    ∫ α in (0 : ℝ)..1, ‖Finset.sum (A.image (fun r : ℕ => ((r ^ d : ℕ) : ℤ))) (fun m => e ((m : ℝ) * α))‖ ^ k =
      PrimePowerShift.moment A d k := by
  unfold PrimePowerShift.moment PrimePowerShift.shifts
  refine intervalIntegral.integral_congr fun α _ => ?_
  have hconj :
      Finset.sum (A.image (fun r : ℕ => -((r ^ d : ℕ) : ℤ)))
        (fun m => Complex.exp (((2 * Real.pi * (m : ℝ) * α : ℝ) : ℂ) * Complex.I)) =
      starRingEnd ℂ (Finset.sum (A.image (fun r : ℕ => ((r ^ d : ℕ) : ℤ))) (fun m => e ((m : ℝ) * α))) := by
    rw [map_sum]
    refine Finset.sum_bij (fun m _ => -m) (fun m hm => ?_) (fun a _ b _ h => neg_inj.mp h)
      (fun m hm => ?_) (fun m _ => ?_)
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_image.mpr ⟨r, hr, by simp⟩
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
      exact ⟨-((r ^ d : ℕ) : ℤ), Finset.mem_image.mpr ⟨r, hr, rfl⟩, by simp⟩
    · rw [← e_neg]; unfold e; congr 1; push_cast; ring
  rw [hconj, Complex.norm_conj]

/-- The `-r^d` exponential sum uses `e` identically to `PrimePowerShift.moment`. -/
lemma moment_neg_shifts_eq (A : Finset ℕ) (d k : ℕ) :
    ∫ α in (0 : ℝ)..1, ‖Finset.sum (PrimePowerShift.shifts A d) (fun m => e ((m : ℝ) * α))‖ ^ k =
      PrimePowerShift.moment A d k := by
  unfold PrimePowerShift.moment
  refine intervalIntegral.integral_congr fun α _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun m _ => by unfold e; congr 1; push_cast; ring

/-- Upper bound showing any bad subset `B ⊆ prsY Y` of shifts without windowed Goldbach pairs has `|B| < |prsY Y| / 2`. -/
lemma bad_lt_half {d s : ℕ} {b₀ C_sup C_pp C_m A δ_exp m Y W' : ℝ} {X M Y2N H : ℕ}
    (hCsup_pos : 0 < C_sup) (hCpp_pos : 0 < C_pp) (hCm_pos : 0 < C_m)
    (hs1 : (1 : ℝ) ≤ (s : ℝ)) (hd_pos : (0 : ℝ) < (d : ℝ)) (hd_le_2sR : (d : ℝ) ≤ 2 * (s : ℝ))
    (hA_pos : 0 < A) (hδ_eq : δ_exp + (6 * (s : ℝ) * b₀ + 4 * (s : ℝ) + 2) = A * ((3 * (d : ℝ)) / 8))
    (hCsup : ∀ (X a q H : ℕ) (α : ℝ), 2000 ≤ X → 2 ≤ q → 400 ≤ H → 2000 * q * H ≤ X →
      let Q := ⌊Real.sqrt (H : ℝ) / 4⌋₊
      ‖H_err X a q H Q α‖ ≤ C_sup * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2)
    (hCpp : ∀ X : ℕ, ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Prime n),
      ArithmeticFunction.vonMangoldt n ≤ C_pp * Real.sqrt (X : ℝ))
    (hm_eq : m = (M : ℝ)) (hm_pos : 0 < m) (hlogm_ge2 : 2 ≤ Real.log m)
    (hY_eq : Y = (Real.log m) ^ A) (hY_ge_400 : 400 ≤ Y)
    (hX2000 : 2000 ≤ X) (hMeven : Even M) (hH400 : 400 ≤ H) (h4000H : 4000 * H ≤ X) (ha_lo : 4 * H ≤ M)
    (hW'16 : 16 ≤ W') (hW'X : W' ≤ (X : ℝ) / 10)
    (hM_lo : (8 / 5 : ℝ) * (X : ℝ) - (17 / 8 : ℝ) * W' ≤ (M : ℝ))
    (hM_hi : (M : ℝ) ≤ (8 / 5 : ℝ) * (X : ℝ) - (15 / 8 : ℝ) * W')
    (h2H_le_W' : 2 * (H : ℝ) ≤ W' / 8)
    (htail_small : 120 * ((2 : ℝ) * (H : ℝ) / 16) ^ 3 / (X : ℝ) ^ 2 ≤ (W' ^ 3 / (X : ℝ) ^ 2) / 4)
    (hpp_small : 2 * C_pp * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤ (W' ^ 3 / (X : ℝ) ^ 2) / 8)
    (hX_W'_ratio : (X : ℝ) / W' ≤ 32 * (Real.log m) ^ b₀)
    (hlogX_le : Real.log (X : ℝ) ≤ Real.log m)
    (hY2N_eq : Y2N = ⌊2 * Y⌋₊) (hY2N_le : (Y2N : ℝ) ≤ 2 * Y)
    (hH_le_4Y : (H : ℝ) ≤ 4 * (2 * Y) ^ d)
    (hprs_Y : Y / (2 * Real.log (2 * Y)) ≤ ((prsY Y).card : ℝ))
    (hlog_gain : ((24 : ℝ) ^ (2 * (s : ℝ)) * C_sup * (18 : ℝ) ^ (2 * (s : ℝ) - 1) *
      (32 : ℝ) ^ (6 * (s : ℝ)) * (2 * (2 : ℝ) ^ d) * C_m * (2 : ℝ) ^ (2 * (s : ℝ)) *
      (8 : ℝ) ^ (2 * (s : ℝ))) * ((A + 2) ^ (2 * (s : ℝ))) + 1 ≤ (Real.log m) ^ δ_exp)
    {B : Finset ℕ} {D : Finset ℤ}
    (hB_sub : B ⊆ prsY Y) (hcard : D.card = B.card)
    (hD_box : ∀ k ∈ D, -(H : ℤ) ≤ k ∧ k ≤ (H : ℤ))
    (hD_no : ∀ k ∈ D, ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧
      (p₁ : ℤ) + (p₂ : ℤ) = (M : ℤ) + 2 * k ∧
      (p₁ : ℝ) < (4 / 5 : ℝ) * (X : ℝ) ∧ (p₂ : ℝ) < (4 / 5 : ℝ) * (X : ℝ))
    (hmom_eq : (∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ (2 * s)) =
      PrimePowerShift.moment B d (2 * s))
    (hmom_le : PrimePowerShift.moment B d (2 * s) ≤
      C_m * (Y2N : ℝ) ^ (((2 * s : ℕ) : ℝ) - (d : ℝ) + (d : ℝ) / 8)) :
    (B.card : ℝ) < ((prsY Y).card : ℝ) / 2 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith only [hs1]
  have hlogm_pos : 0 < Real.log m := by linarith only [hlogm_ge2]
  have hY_pos : 0 < Y := by linarith only [hY_ge_400]
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hW'_pos : 0 < W' := by linarith only [hW'16]
  have hwin := window_2s_energy_grh hCsup_pos hCpp_pos hs1 hCsup hCpp
    hX2000 hMeven hH400 h4000H ha_lo hW'16 hW'X hM_lo hM_hi h2H_le_W' htail_small hpp_small hD_box hD_no
  rw [hcard] at hwin
  have h2s_nat : (2 * (s : ℝ)) = ((2 * s : ℕ) : ℝ) := by push_cast; ring
  have hint_eq : (∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ (2 * (s : ℝ))) =
      PrimePowerShift.moment B d (2 * s) := by
    rw [← hmom_eq]
    refine intervalIntegral.integral_congr fun α _ => ?_
    rw [h2s_nat, Real.rpow_natCast]
  rw [hint_eq] at hwin
  have hexp_nn : 0 ≤ ((2 * s : ℕ) : ℝ) - (d : ℝ) + (d : ℝ) / 8 := by
    rw [← h2s_nat]; linarith only [hd_le_2sR, hd_pos]
  have hexp_le_2s : ((2 * s : ℕ) : ℝ) - (d : ℝ) + (d : ℝ) / 8 ≤ 2 * (s : ℝ) := by
    rw [← h2s_nat]; linarith only [hd_pos]
  have hY2N_pow : (Y2N : ℝ) ^ (((2 * s : ℕ) : ℝ) - (d : ℝ) + (d : ℝ) / 8) ≤
      (2 : ℝ) ^ (2 * (s : ℝ)) * Y ^ (2 * (s : ℝ) - (d : ℝ) + (d : ℝ) / 8) := by
    have h2exp : (2 : ℝ) ^ (((2 * s : ℕ) : ℝ) - (d : ℝ) + (d : ℝ) / 8) ≤ (2 : ℝ) ^ (2 * (s : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le_2s
    calc (Y2N : ℝ) ^ (((2 * s : ℕ) : ℝ) - (d : ℝ) + (d : ℝ) / 8)
        ≤ (2 * Y) ^ (((2 * s : ℕ) : ℝ) - (d : ℝ) + (d : ℝ) / 8) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hY2N_le hexp_nn
      _ = (2 : ℝ) ^ (((2 * s : ℕ) : ℝ) - (d : ℝ) + (d : ℝ) / 8) *
            Y ^ (((2 * s : ℕ) : ℝ) - (d : ℝ) + (d : ℝ) / 8) :=
          Real.mul_rpow (by norm_num) hY_pos.le
      _ ≤ (2 : ℝ) ^ (2 * (s : ℝ)) * Y ^ (2 * (s : ℝ) - (d : ℝ) + (d : ℝ) / 8) := by
          rw [h2s_nat] at h2exp ⊢
          exact mul_le_mul_of_nonneg_right h2exp (Real.rpow_nonneg hY_pos.le _)
  have hsqrtH : Real.sqrt (H : ℝ) ≤ (2 * (2 : ℝ) ^ d) * Y ^ ((d : ℝ) / 2) := by
    have h1 : Real.sqrt (H : ℝ) ≤ Real.sqrt (4 * (2 * Y) ^ d) := Real.sqrt_le_sqrt hH_le_4Y
    have h2 : Real.sqrt (4 * (2 * Y) ^ d) = 2 * (2 * Y) ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast (2 * Y) d, ← Real.rpow_mul (by positivity)]
      congr 2; ring
    have h3 : (2 * Y) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) / 2) * Y ^ ((d : ℝ) / 2) :=
      Real.mul_rpow (by norm_num) hY_pos.le
    have h4 : (2 : ℝ) ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ d := by
      rw [← Real.rpow_natCast (2 : ℝ) d]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hd_pos])
    have h5 : 2 * ((2 : ℝ) ^ ((d : ℝ) / 2) * Y ^ ((d : ℝ) / 2)) ≤ 2 * ((2 : ℝ) ^ d * Y ^ ((d : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hY_pos.le _)) (by norm_num)
    linarith only [h1, h2, h3, h5]
  have hXW_pow : ((X : ℝ) / W') ^ (6 * (s : ℝ)) ≤
      (32 : ℝ) ^ (6 * (s : ℝ)) * (Real.log m) ^ (6 * (s : ℝ) * b₀) := by
    calc ((X : ℝ) / W') ^ (6 * (s : ℝ))
        ≤ (32 * (Real.log m) ^ b₀) ^ (6 * (s : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hX_W'_ratio (by positivity)
      _ = (32 : ℝ) ^ (6 * (s : ℝ)) * ((Real.log m) ^ b₀) ^ (6 * (s : ℝ)) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = (32 : ℝ) ^ (6 * (s : ℝ)) * (Real.log m) ^ (6 * (s : ℝ) * b₀) := by
          rw [← Real.rpow_mul hlogm_pos.le]; congr 2; ring
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hlogX_pow : (Real.log (X : ℝ)) ^ (2 * (s : ℝ) + 1) ≤ (Real.log m) ^ (2 * (s : ℝ) + 1) :=
    Real.rpow_le_rpow hlogX_nn hlogX_le (by positivity)
  have hmom2 : PrimePowerShift.moment B d (2 * s) ≤
      C_m * ((2 : ℝ) ^ (2 * (s : ℝ)) * Y ^ (2 * (s : ℝ) - (d : ℝ) + (d : ℝ) / 8)) :=
    hmom_le.trans (mul_le_mul_of_nonneg_left hY2N_pow hCm_pos.le)
  have hmom_nn : 0 ≤ PrimePowerShift.moment B d (2 * s) := by
    rw [← hint_eq]
    exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  set C_lead : ℝ := (24 : ℝ) ^ (2 * (s : ℝ)) * C_sup * (18 : ℝ) ^ (2 * (s : ℝ) - 1)
  have hClead_nn : 0 ≤ C_lead := by positivity
  have hstep1 : (B.card : ℝ) ^ (2 * (s : ℝ)) ≤
      C_lead * ((32 : ℝ) ^ (6 * (s : ℝ)) * (Real.log m) ^ (6 * (s : ℝ) * b₀)) *
        (Real.log m) ^ (2 * (s : ℝ) + 1) * ((2 * (2 : ℝ) ^ d) * Y ^ ((d : ℝ) / 2)) *
        (C_m * ((2 : ℝ) ^ (2 * (s : ℝ)) * Y ^ (2 * (s : ℝ) - (d : ℝ) + (d : ℝ) / 8))) := by
    have hp1 : C_lead * ((X : ℝ) / W') ^ (6 * (s : ℝ)) ≤
        C_lead * ((32 : ℝ) ^ (6 * (s : ℝ)) * (Real.log m) ^ (6 * (s : ℝ) * b₀)) :=
      mul_le_mul_of_nonneg_left hXW_pow hClead_nn
    have hp2 : C_lead * ((X : ℝ) / W') ^ (6 * (s : ℝ)) * (Real.log (X : ℝ)) ^ (2 * (s : ℝ) + 1) ≤
        C_lead * ((32 : ℝ) ^ (6 * (s : ℝ)) * (Real.log m) ^ (6 * (s : ℝ) * b₀)) * (Real.log m) ^ (2 * (s : ℝ) + 1) :=
      mul_le_mul hp1 hlogX_pow (Real.rpow_nonneg hlogX_nn _) (by positivity)
    have hp3 : C_lead * ((X : ℝ) / W') ^ (6 * (s : ℝ)) * (Real.log (X : ℝ)) ^ (2 * (s : ℝ) + 1) * Real.sqrt (H : ℝ) ≤
        C_lead * ((32 : ℝ) ^ (6 * (s : ℝ)) * (Real.log m) ^ (6 * (s : ℝ) * b₀)) * (Real.log m) ^ (2 * (s : ℝ) + 1) *
          ((2 * (2 : ℝ) ^ d) * Y ^ ((d : ℝ) / 2)) :=
      mul_le_mul hp2 hsqrtH (Real.sqrt_nonneg _) (by positivity)
    have hp4 := mul_le_mul hp3 hmom2 hmom_nn (by positivity)
    exact hwin.trans hp4
  have hY_comb : Y ^ ((d : ℝ) / 2) * Y ^ (2 * (s : ℝ) - (d : ℝ) + (d : ℝ) / 8) =
      Y ^ (2 * (s : ℝ) - (3 * (d : ℝ)) / 8) := by
    rw [← Real.rpow_add hY_pos]; congr 1; ring
  have hL_comb : (Real.log m) ^ (6 * (s : ℝ) * b₀) * (Real.log m) ^ (2 * (s : ℝ) + 1) =
      (Real.log m) ^ (6 * (s : ℝ) * b₀ + 2 * (s : ℝ) + 1) := by
    rw [← Real.rpow_add hlogm_pos]; congr 1; ring
  set C_mid : ℝ := C_lead * (32 : ℝ) ^ (6 * (s : ℝ)) * (2 * (2 : ℝ) ^ d) * C_m * (2 : ℝ) ^ (2 * (s : ℝ))
  have hB_upper : (B.card : ℝ) ^ (2 * (s : ℝ)) ≤
      C_mid * (Real.log m) ^ (6 * (s : ℝ) * b₀ + 2 * (s : ℝ) + 1) * Y ^ (2 * (s : ℝ) - (3 * (d : ℝ)) / 8) := by
    refine hstep1.trans_eq ?_
    calc _ = C_mid * ((Real.log m) ^ (6 * (s : ℝ) * b₀) * (Real.log m) ^ (2 * (s : ℝ) + 1)) *
              (Y ^ ((d : ℝ) / 2) * Y ^ (2 * (s : ℝ) - (d : ℝ) + (d : ℝ) / 8)) := by dsimp only [C_mid]; ring
      _ = _ := by rw [hL_comb, hY_comb]
  have hlog2Y_le : Real.log (2 * Y) ≤ (A + 2) * Real.log m := by
    have h1 : Real.log (2 * Y) = Real.log 2 + A * Real.log (Real.log m) := by
      rw [Real.log_mul (by norm_num) hY_pos.ne', hY_eq, Real.log_rpow hlogm_pos]
    have h2 : Real.log 2 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
    have h3 : Real.log (Real.log m) ≤ Real.log m := by
      have := Real.log_le_sub_one_of_pos hlogm_pos; linarith only [this]
    have h4 : A * Real.log (Real.log m) ≤ A * Real.log m := mul_le_mul_of_nonneg_left h3 hA_pos.le
    linarith only [h1, h2, h4, hlogm_ge2]
  have hlog2Y_pos : 0 < Real.log (2 * Y) := Real.log_pos (by linarith only [hY_ge_400])
  have hprs_half : Y / (8 * (A + 2) * Real.log m) ≤ ((prsY Y).card : ℝ) / 2 := by
    have h1 : Y / (4 * Real.log (2 * Y)) = (Y / (2 * Real.log (2 * Y))) / 2 := by ring
    have h2 : Y / (8 * (A + 2) * Real.log m) ≤ Y / (4 * Real.log (2 * Y)) :=
      div_le_div_of_nonneg_left hY_pos.le (by positivity) (by nlinarith only [hlog2Y_le, hlog2Y_pos])
    linarith only [hprs_Y, h1, h2]
  have hstrict : (B.card : ℝ) ^ (2 * (s : ℝ)) < (((prsY Y).card : ℝ) / 2) ^ (2 * (s : ℝ)) := by
    have hden_pos : 0 < (8 * (A + 2) * Real.log m) ^ (2 * (s : ℝ)) := by positivity
    have hY_split : Y ^ (2 * (s : ℝ) - (3 * (d : ℝ)) / 8) * Y ^ ((3 * (d : ℝ)) / 8) = Y ^ (2 * (s : ℝ)) := by
      rw [← Real.rpow_add hY_pos]; congr 1; ring
    have hY_gain : Y ^ ((3 * (d : ℝ)) / 8) = (Real.log m) ^ (A * ((3 * (d : ℝ)) / 8)) := by
      rw [hY_eq, ← Real.rpow_mul hlogm_pos.le]
    have hlog_comp : (C_mid * (8 : ℝ) ^ (2 * (s : ℝ))) * (A + 2) ^ (2 * (s : ℝ)) *
        (Real.log m) ^ (6 * (s : ℝ) * b₀ + 4 * (s : ℝ) + 1) < Y ^ ((3 * (d : ℝ)) / 8) := by
      have h1 : (C_mid * (8 : ℝ) ^ (2 * (s : ℝ))) * (A + 2) ^ (2 * (s : ℝ)) < (Real.log m) ^ δ_exp := by
        have hEq : C_mid * (8 : ℝ) ^ (2 * (s : ℝ)) =
            (24 : ℝ) ^ (2 * (s : ℝ)) * C_sup * (18 : ℝ) ^ (2 * (s : ℝ) - 1) *
              (32 : ℝ) ^ (6 * (s : ℝ)) * (2 * (2 : ℝ) ^ d) * C_m * (2 : ℝ) ^ (2 * (s : ℝ)) *
              (8 : ℝ) ^ (2 * (s : ℝ)) := by dsimp only [C_mid, C_lead]
        rw [hEq]; linarith only [hlog_gain]
      have h2 : (Real.log m) ^ (6 * (s : ℝ) * b₀ + 4 * (s : ℝ) + 1) ≤
          (Real.log m) ^ (6 * (s : ℝ) * b₀ + 4 * (s : ℝ) + 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogm_ge2]) (by linarith)
      calc (C_mid * (8 : ℝ) ^ (2 * (s : ℝ))) * (A + 2) ^ (2 * (s : ℝ)) *
              (Real.log m) ^ (6 * (s : ℝ) * b₀ + 4 * (s : ℝ) + 1)
          < (Real.log m) ^ δ_exp * (Real.log m) ^ (6 * (s : ℝ) * b₀ + 4 * (s : ℝ) + 1) :=
            mul_lt_mul_of_pos_right h1 (by positivity)
        _ ≤ (Real.log m) ^ δ_exp * (Real.log m) ^ (6 * (s : ℝ) * b₀ + 4 * (s : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (Real.log m) ^ (δ_exp + (6 * (s : ℝ) * b₀ + 4 * (s : ℝ) + 2)) := by
            rw [← Real.rpow_add hlogm_pos]
        _ = Y ^ ((3 * (d : ℝ)) / 8) := by rw [hY_gain, hδ_eq]
    have hmul_lt : (B.card : ℝ) ^ (2 * (s : ℝ)) * (8 * (A + 2) * Real.log m) ^ (2 * (s : ℝ)) <
        Y ^ (2 * (s : ℝ)) := by
      have h8A : (8 * (A + 2) * Real.log m) ^ (2 * (s : ℝ)) =
          (8 : ℝ) ^ (2 * (s : ℝ)) * (A + 2) ^ (2 * (s : ℝ)) * (Real.log m) ^ (2 * (s : ℝ)) := by
        rw [Real.mul_rpow (by positivity) hlogm_pos.le, Real.mul_rpow (by norm_num) (by positivity)]
      have hL2 : (Real.log m) ^ (6 * (s : ℝ) * b₀ + 2 * (s : ℝ) + 1) * (Real.log m) ^ (2 * (s : ℝ)) =
          (Real.log m) ^ (6 * (s : ℝ) * b₀ + 4 * (s : ℝ) + 1) := by
        rw [← Real.rpow_add hlogm_pos]; congr 1; ring
      calc (B.card : ℝ) ^ (2 * (s : ℝ)) * (8 * (A + 2) * Real.log m) ^ (2 * (s : ℝ))
          ≤ (C_mid * (Real.log m) ^ (6 * (s : ℝ) * b₀ + 2 * (s : ℝ) + 1) * Y ^ (2 * (s : ℝ) - (3 * (d : ℝ)) / 8)) *
            ((8 : ℝ) ^ (2 * (s : ℝ)) * (A + 2) ^ (2 * (s : ℝ)) * (Real.log m) ^ (2 * (s : ℝ))) := by
              rw [← h8A]; exact mul_le_mul_of_nonneg_right hB_upper hden_pos.le
        _ = ((C_mid * (8 : ℝ) ^ (2 * (s : ℝ))) * (A + 2) ^ (2 * (s : ℝ)) *
              ((Real.log m) ^ (6 * (s : ℝ) * b₀ + 2 * (s : ℝ) + 1) * (Real.log m) ^ (2 * (s : ℝ)))) *
              Y ^ (2 * (s : ℝ) - (3 * (d : ℝ)) / 8) := by ring
        _ = ((C_mid * (8 : ℝ) ^ (2 * (s : ℝ))) * (A + 2) ^ (2 * (s : ℝ)) *
              (Real.log m) ^ (6 * (s : ℝ) * b₀ + 4 * (s : ℝ) + 1)) *
              Y ^ (2 * (s : ℝ) - (3 * (d : ℝ)) / 8) := by rw [hL2]
        _ < Y ^ ((3 * (d : ℝ)) / 8) * Y ^ (2 * (s : ℝ) - (3 * (d : ℝ)) / 8) :=
              mul_lt_mul_of_pos_right hlog_comp (Real.rpow_pos_of_pos hY_pos _)
        _ = Y ^ (2 * (s : ℝ)) := by rw [mul_comm, hY_split]
    have hdiv_lt : (B.card : ℝ) ^ (2 * (s : ℝ)) < (Y / (8 * (A + 2) * Real.log m)) ^ (2 * (s : ℝ)) := by
      rw [Real.div_rpow hY_pos.le (by positivity), lt_div_iff₀ hden_pos]
      exact hmul_lt
    exact hdiv_lt.trans_le (Real.rpow_le_rpow (by positivity) hprs_half (by positivity))
  by_contra hnot
  push_neg at hnot
  have := Real.rpow_le_rpow (by positivity) hnot (by positivity : 0 ≤ 2 * (s : ℝ))
  linarith only [hstrict, this]

end KcSSE

theorem Conjectures.Goldbach.KcDeviationShortShiftsExistence : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ (d : ℕ), 2 ≤ d → ∀ (b₀ ε : ℝ), 0 ≤ b₀ → 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ), Even M → C ≤ (M : ℝ) → ∃ (r p q p' q' : ℕ), Nat.Prime r ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime p' ∧ Nat.Prime q' ∧ (r : ℝ) ^ d ≤ (M : ℝ) ^ (8 / 33 + ε) ∧ p + q + 2 * r ^ d = M ∧ |(p : ℝ) - q| ≤ (M : ℝ) / (Real.log (M : ℝ)) ^ b₀ ∧ p' + q' = M + 2 * r ^ d ∧ |(p' : ℝ) - q'| ≤ (M : ℝ) / (Real.log (M : ℝ)) ^ b₀) := by
  classical
  dsimp only
  intro d hd b₀ ε hb₀ hε
  obtain ⟨C_sup, hCsup_pos, hCsup⟩ := norm_Herr_sup_le LFunction_eq_zero_re
  obtain ⟨C_pp, hCpp_pos, hCpp⟩ := exists_prime_power_sum_le
  obtain ⟨s, hs2, hd_le_2s, hmom⟩ := KcSSE.moment_bound_all_d d hd
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd_le_2sR : (d : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hd_le_2s
  set u : ℝ := (d : ℝ) / 8
  have hu_pos : 0 < u := by positivity
  obtain ⟨C_m, hCm_pos, hCm_ev⟩ := hmom u hu_pos
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp hCm_ev
  obtain ⟨Y₀, hY₀4, hprs⟩ := KcSSE.prsY_card_lower_bound
  -- Choose polylog exponent A large enough so Y^(3*d/8) beats all log M factors!
  set K_const : ℝ := (24 : ℝ) ^ (2 * (s : ℝ)) * C_sup * (18 : ℝ) ^ (2 * (s : ℝ) - 1) *
      (32 : ℝ) ^ (6 * (s : ℝ)) * (2 * (2 : ℝ) ^ d) * C_m * (2 : ℝ) ^ (2 * (s : ℝ)) *
      (8 : ℝ) ^ (2 * (s : ℝ))
  have hK_pos : 0 < K_const := by positivity
  set A : ℝ := (16 * (s : ℝ) * (3 * b₀ + 4)) / (d : ℝ) + 4
  have hA_pos : 0 < A := by positivity
  -- Exponent gain: A * (3 * d / 8) > 6 * s * b₀ + 4 * s + 2!
  have hA_gain : 6 * (s : ℝ) * b₀ + 4 * (s : ℝ) + 2 < A * ((3 * (d : ℝ)) / 8) := by
    have h1 : ((16 * (s : ℝ) * (3 * b₀ + 4)) / (d : ℝ)) * ((3 * (d : ℝ)) / 8) =
        6 * (s : ℝ) * (3 * b₀ + 4) := by field_simp [hd_pos.ne']; ring
    have h2 : A * ((3 * (d : ℝ)) / 8) = 6 * (s : ℝ) * (3 * b₀ + 4) + 3 * (d : ℝ) / 2 := by
      dsimp only [A]; rw [add_mul, h1]; ring
    nlinarith [hs1, hd_pos, hb₀]
  set δ_exp : ℝ := A * ((3 * (d : ℝ)) / 8) - (6 * (s : ℝ) * b₀ + 4 * (s : ℝ) + 2)
  have hδ_pos : 0 < δ_exp := by dsimp only [δ_exp]; linarith only [hA_gain]
  -- Collect all asymptotic conditions on real m = (M : ℝ)
  have ev_M : ∀ᶠ m : ℝ in atTop,
      (10000 : ℝ) ≤ m ∧
      Real.exp 2 ≤ m ∧
      (100 : ℝ) ≤ m ^ (1 / 16 : ℝ) ∧
      (Real.log m) ^ A ≥ max Y₀ (max (m₀ : ℝ) 400) ∧
      (2 : ℝ) * ((2 : ℝ) * (Real.log m) ^ A) ^ d + 400 ≤ m ^ (1 / 16 : ℝ) ∧
      (4 : ℝ) * (Real.log m) ^ b₀ ≤ m ^ (1 / 16 : ℝ) ∧
      (16 * (C_pp + 1)) * (Real.log m) ^ (1 : ℝ) ≤ m ^ (1 / 8 : ℝ) ∧
      (2 : ℝ) * (4000 * (2 * (2 * (Real.log m) ^ A) ^ d + 400)) ≤ m ∧
      ((2 : ℝ) * (Real.log m) ^ A) ^ d ≤ m ^ (8 / 33 + ε) ∧
      (K_const * ((A + 2) ^ (2 * (s : ℝ))) + 1) ≤ (Real.log m) ^ δ_exp := by
    have h1 : ∀ᶠ m : ℝ in atTop, (Real.log m) ^ A ≥ max Y₀ (max (m₀ : ℝ) 400) :=
      ((tendsto_rpow_atTop hA_pos).comp Real.tendsto_log_atTop).eventually
        (eventually_ge_atTop (max Y₀ (max (m₀ : ℝ) 400)))
    have h2 : ∀ᶠ m : ℝ in atTop, (2 : ℝ) * ((2 : ℝ) * (Real.log m) ^ A) ^ d + 400 ≤ m ^ (1 / 16 : ℝ) := by
      filter_upwards [KcSSE.eventually_log_rpow_le_rpow (2 * (2 : ℝ) ^ d * 2) (A * (d : ℝ)) (by norm_num : (0 : ℝ) < 1 / 16),
          KcSSE.eventually_const_le_rpow 800 (by norm_num : (0 : ℝ) < 1 / 16),
          eventually_ge_atTop (Real.exp 1)] with m hm1 hm2 hme
      have hlog1 : 1 ≤ Real.log m := (Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])).mpr hme
      have hpow : ((2 : ℝ) * (Real.log m) ^ A) ^ d = (2 : ℝ) ^ d * (Real.log m) ^ (A * (d : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast ((Real.log m) ^ A) d, ← Real.rpow_mul (by linarith)]
      rw [hpow]; linarith
    have h3 : ∀ᶠ m : ℝ in atTop, (4 : ℝ) * (Real.log m) ^ b₀ ≤ m ^ (1 / 16 : ℝ) :=
      KcSSE.eventually_log_rpow_le_rpow 4 b₀ (by norm_num)
    have h4 : ∀ᶠ m : ℝ in atTop, (16 * (C_pp + 1)) * (Real.log m) ^ (1 : ℝ) ≤ m ^ (1 / 8 : ℝ) :=
      KcSSE.eventually_log_rpow_le_rpow (16 * (C_pp + 1)) 1 (by norm_num)
    have h6 : ∀ᶠ m : ℝ in atTop, (2 : ℝ) * (4000 * (2 * (2 * (Real.log m) ^ A) ^ d + 400)) ≤ m := by
      filter_upwards [h2, KcSSE.eventually_const_le_rpow 8000 (by norm_num : (0 : ℝ) < 15 / 16),
          eventually_ge_atTop (1 : ℝ)] with m hm2 hm8 hm1
      have hmpos : 0 < m := by linarith
      calc (2 : ℝ) * (4000 * (2 * (2 * (Real.log m) ^ A) ^ d + 400))
          ≤ 8000 * m ^ (1 / 16 : ℝ) := by linarith
        _ ≤ m ^ (15 / 16 : ℝ) * m ^ (1 / 16 : ℝ) := by gcongr
        _ = m := by rw [← Real.rpow_add hmpos]; norm_num
    have h7 : ∀ᶠ m : ℝ in atTop, ((2 : ℝ) * (Real.log m) ^ A) ^ d ≤ m ^ (8 / 33 + ε) := by
      filter_upwards [KcSSE.eventually_log_rpow_le_rpow ((2 : ℝ) ^ d) (A * (d : ℝ)) (by positivity : (0 : ℝ) < 8 / 33 + ε),
          eventually_ge_atTop (Real.exp 1)] with m hm hme
      have hlog1 : 1 ≤ Real.log m := (Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])).mpr hme
      rw [mul_pow, ← Real.rpow_natCast ((Real.log m) ^ A) d, ← Real.rpow_mul (by linarith)]
      exact hm
    have h8 : ∀ᶠ m : ℝ in atTop, (K_const * ((A + 2) ^ (2 * (s : ℝ))) + 1) ≤ (Real.log m) ^ δ_exp :=
      ((tendsto_rpow_atTop hδ_pos).comp Real.tendsto_log_atTop).eventually
        (eventually_ge_atTop (K_const * ((A + 2) ^ (2 * (s : ℝ))) + 1))
    filter_upwards
      [eventually_ge_atTop (10000 : ℝ), eventually_ge_atTop (Real.exp 2),
       KcSSE.eventually_const_le_rpow 100 (by norm_num : (0 : ℝ) < 1 / 16),
       h1, h2, h3, h4, h6, h7, h8]
      with m a1 a2 a2b a3 a4 a5 a6 a8 a9 a10
    exact ⟨a1, a2, a2b, a3, a4, a5, a6, a8, a9, a10⟩
  obtain ⟨C0, hC0⟩ := Filter.eventually_atTop.mp ev_M
  refine ⟨max C0 10000, by linarith [le_max_right C0 10000], fun M hMeven hM => ?_⟩
  set m : ℝ := (M : ℝ)
  obtain ⟨hm10000, hme2, hm116_100, hY_big, hH_small, hW_denom, hpp_asymp, hH_lin, h2Yd_le, hlog_gain⟩ :=
    hC0 m (le_trans (le_max_left _ _) hM)
  have hm_pos : 0 < m := by linarith
  have hlogm_ge2 : 2 ≤ Real.log m := by
    have := Real.log_le_log (Real.exp_pos 2) hme2
    rwa [Real.log_exp] at this
  have hlogm_pos : 0 < Real.log m := by linarith
  set Y : ℝ := (Real.log m) ^ A
  have hY_ge_Y0 : Y₀ ≤ Y := le_trans (le_max_left _ _) hY_big
  have hY_ge_m0 : (m₀ : ℝ) ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY_big
  have hY_ge_400 : 400 ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hY_big
  have hY_pos : 0 < Y := by linarith
  set W : ℝ := m / (4 * (Real.log m) ^ b₀)
  have hW_pos : 0 < W := by positivity
  have hW_ge_m15 : m ^ (15 / 16 : ℝ) ≤ W := by
    dsimp only [W]
    rw [le_div_iff₀ (by positivity)]
    calc m ^ (15 / 16 : ℝ) * (4 * (Real.log m) ^ b₀)
        ≤ m ^ (15 / 16 : ℝ) * m ^ (1 / 16 : ℝ) := mul_le_mul_of_nonneg_left hW_denom (by positivity)
      _ = m := by rw [← Real.rpow_add hm_pos]; norm_num
  have hW_le_m4 : W ≤ m / 4 := by
    dsimp only [W]
    have h1 : (1 : ℝ) ≤ (Real.log m) ^ b₀ := Real.one_le_rpow (by linarith only [hlogm_ge2]) hb₀
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [h1, hm_pos]
  set W' : ℝ := W / 8
  have hW'_pos : 0 < W' := by positivity
  have hW'_le_m32 : W' ≤ m / 32 := by dsimp only [W']; linarith only [hW_le_m4]
  have hW'_ge_m78 : m ^ (7 / 8 : ℝ) ≤ W' := by
    have h1 : (8 : ℝ) ≤ m ^ (1 / 16 : ℝ) := by linarith only [hm116_100]
    have h2 : m ^ (7 / 8 : ℝ) * 8 ≤ m ^ (15 / 16 : ℝ) := by
      calc m ^ (7 / 8 : ℝ) * 8 ≤ m ^ (7 / 8 : ℝ) * m ^ (1 / 16 : ℝ) := by gcongr
        _ = m ^ (15 / 16 : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
    dsimp only [W']; linarith only [h2, hW_ge_m15]
  have hm78_ge : (1000 : ℝ) ≤ m ^ (7 / 8 : ℝ) := by
    have h1 : (10000 : ℝ) ≤ (m ^ (1 / 16 : ℝ)) ^ (2 : ℕ) := by
      calc (10000 : ℝ) = (100 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (m ^ (1 / 16 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) hm116_100 2
    have h2 : (m ^ (1 / 16 : ℝ)) ^ (2 : ℕ) = m ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
    have h3 : m ^ (1 / 8 : ℝ) ≤ m ^ (7 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hm10000]) (by norm_num)
    linarith only [h1, h2, h3]
  have hW'16 : 16 ≤ W' := by linarith only [hW'_ge_m78, hm78_ge]
  set X : ℕ := ⌊(5 / 8 : ℝ) * m + (5 / 4 : ℝ) * W'⌋₊
  have hX_le : (X : ℝ) ≤ (5 / 8 : ℝ) * m + (5 / 4 : ℝ) * W' := Nat.floor_le (by positivity)
  have hX_gt : (5 / 8 : ℝ) * m + (5 / 4 : ℝ) * W' - 1 < (X : ℝ) := by
    have := Nat.lt_floor_add_one ((5 / 8 : ℝ) * m + (5 / 4 : ℝ) * W')
    linarith only [this]
  have hX_ge_m2 : m / 2 ≤ (X : ℝ) := by linarith only [hX_gt, hm10000, hW'_pos]
  have hX_le_m : (X : ℝ) ≤ m := by linarith only [hX_le, hW'_le_m32]
  have hX2000 : 2000 ≤ X := by
    have : (2000 : ℝ) ≤ (X : ℝ) := by linarith only [hX_ge_m2, hm10000]
    exact_mod_cast this
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith only [hX_ge_m2, hm_pos]
  have hW'X : W' ≤ (X : ℝ) / 10 := by linarith only [hW'_le_m32, hX_ge_m2]
  have hM_lo : (8 / 5 : ℝ) * (X : ℝ) - (17 / 8 : ℝ) * W' ≤ m := by linarith only [hX_le, hW'_pos]
  have hM_hi : m ≤ (8 / 5 : ℝ) * (X : ℝ) - (15 / 8 : ℝ) * W' := by linarith only [hX_gt, hW'16]
  set Y2N : ℕ := ⌊2 * Y⌋₊
  have hY2N_ge_m0 : m₀ ≤ Y2N := by
    have : (m₀ : ℝ) ≤ 2 * Y := by linarith only [hY_ge_m0, hY_pos]
    exact Nat.le_floor this
  have hY2N_le : (Y2N : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
  have hY2N_ge_Y : Y ≤ (Y2N : ℝ) := by
    have := Nat.lt_floor_add_one (2 * Y)
    linarith only [this, hY_ge_400]
  set H : ℕ := 2 * Y2N ^ d + 400
  have hH400 : 400 ≤ H := by omega
  have hH_le_R : (H : ℝ) ≤ 2 * (2 * Y) ^ d + 400 := by
    have h1 : (Y2N : ℝ) ^ d ≤ (2 * Y) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hY2N_le d
    have h2 : (H : ℝ) = 2 * (Y2N : ℝ) ^ d + 400 := by dsimp only [H]; push_cast; ring
    linarith only [h1, h2]
  have hH_le_m16 : (H : ℝ) ≤ m ^ (1 / 16 : ℝ) := hH_le_R.trans hH_small
  have hH_le_4Y : (H : ℝ) ≤ 4 * (2 * Y) ^ d := by
    have h1 : (400 : ℝ) ≤ (2 * Y) ^ d := by
      calc (400 : ℝ) ≤ 2 * Y := by linarith only [hY_ge_400]
        _ ≤ (2 * Y) ^ d := le_self_pow₀ (by linarith only [hY_ge_400]) (by omega)
    linarith only [hH_le_R, h1]
  have h4000H : 4000 * H ≤ X := by
    have h1 : (4000 : ℝ) * (H : ℝ) ≤ (X : ℝ) := by linarith only [hH_le_R, hH_lin, hX_ge_m2]
    exact_mod_cast h1
  have ha_lo : 4 * H ≤ M := by
    have h1 : (4 : ℝ) * (H : ℝ) ≤ m := by linarith only [hH_le_R, hH_lin, hm10000]
    dsimp only [m] at h1
    exact_mod_cast h1
  have h2H_le_W' : 2 * (H : ℝ) ≤ W' / 8 := by
    have h1 : (16 : ℝ) * m ^ (1 / 16 : ℝ) ≤ m ^ (7 / 8 : ℝ) := by
      have h2 : (16 : ℝ) ≤ m ^ (1 / 16 : ℝ) := by linarith only [hm116_100]
      calc (16 : ℝ) * m ^ (1 / 16 : ℝ) ≤ m ^ (1 / 16 : ℝ) * m ^ (1 / 16 : ℝ) := by gcongr
        _ = m ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
        _ ≤ m ^ (7 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hm10000]) (by norm_num)
    linarith only [h1, hH_le_m16, hW'_ge_m78]
  -- Verify htail_small and hpp_small!
  have hW'_eq : W' = m / (32 * (Real.log m) ^ b₀) := by dsimp only [W', W]; ring
  have htail_small : 120 * ((2 : ℝ) * (H : ℝ) / 16) ^ 3 / (X : ℝ) ^ 2 ≤ (W' ^ 3 / (X : ℝ) ^ 2) / 4 := by
    have hH3 : ((2 : ℝ) * (H : ℝ) / 16) ^ 3 ≤ (W' / 64) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [h2H_le_W']) 3
    have h1 : 4 * (120 * ((2 : ℝ) * (H : ℝ) / 16) ^ 3) ≤ W' ^ 3 := by
      have h2 : 4 * (120 * (W' / 64) ^ 3) = (480 / 262144 : ℝ) * W' ^ 3 := by ring
      nlinarith only [hH3, h2, pow_nonneg hW'_pos.le 3]
    have h3 : (4 * (120 * ((2 : ℝ) * (H : ℝ) / 16) ^ 3)) / (X : ℝ) ^ 2 ≤ W' ^ 3 / (X : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right h1 (sq_nonneg (X : ℝ))
    have h4 : (4 * (120 * ((2 : ℝ) * (H : ℝ) / 16) ^ 3)) / (X : ℝ) ^ 2 =
        4 * (120 * ((2 : ℝ) * (H : ℝ) / 16) ^ 3 / (X : ℝ) ^ 2) := by ring
    linarith only [h3, h4]
  have hX_W'_ratio : (X : ℝ) / W' ≤ 32 * (Real.log m) ^ b₀ := by
    rw [div_le_iff₀ hW'_pos, hW'_eq]
    calc (X : ℝ) ≤ m := hX_le_m
      _ = 32 * (Real.log m) ^ b₀ * (m / (32 * (Real.log m) ^ b₀)) := by
          field_simp [show (Real.log m) ^ b₀ ≠ 0 by positivity]
  have hlogX_le : Real.log (X : ℝ) ≤ Real.log m := Real.log_le_log hXpos hX_le_m
  have hpp_small : 2 * C_pp * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤ (W' ^ 3 / (X : ℝ) ^ 2) / 8 := by
    have hsqX : Real.sqrt (X : ℝ) ≤ m ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hX_le_m
    have h58 : m ^ (5 / 8 : ℝ) ≤ W' ^ 3 / (X : ℝ) ^ 2 := by
      have hnum : m ^ (21 / 8 : ℝ) ≤ W' ^ 3 := by
        calc m ^ (21 / 8 : ℝ) = (m ^ (7 / 8 : ℝ)) ^ (3 : ℕ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
          _ ≤ W' ^ 3 := pow_le_pow_left₀ (by positivity) hW'_ge_m78 3
      have hden : (X : ℝ) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hXpos.le hX_le_m 2
      calc m ^ (5 / 8 : ℝ) = m ^ (21 / 8 : ℝ) / m ^ 2 := by
            rw [← Real.rpow_two m, ← Real.rpow_sub hm_pos]; norm_num
        _ ≤ W' ^ 3 / (X : ℝ) ^ 2 := div_le_div₀ (by positivity) hnum (sq_pos_of_pos hXpos) hden
    have h16log : 16 * (C_pp + 1) * Real.log m ≤ m ^ (1 / 8 : ℝ) := by
      simpa only [Real.rpow_one] using hpp_asymp
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
    have hmul : 16 * C_pp * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤ m ^ (5 / 8 : ℝ) := by
      have h1 : 16 * C_pp * Real.sqrt (X : ℝ) ≤ 16 * (C_pp + 1) * m ^ (1 / 2 : ℝ) :=
        mul_le_mul (by linarith only [hCpp_pos]) hsqX (Real.sqrt_nonneg _) (by positivity)
      have h2 := mul_le_mul h1 hlogX_le hlogX_nn (by positivity)
      calc 16 * C_pp * Real.sqrt (X : ℝ) * Real.log (X : ℝ)
          ≤ 16 * (C_pp + 1) * m ^ (1 / 2 : ℝ) * Real.log m := h2
        _ = (16 * (C_pp + 1) * Real.log m) * m ^ (1 / 2 : ℝ) := by ring
        _ ≤ m ^ (1 / 8 : ℝ) * m ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h16log (by positivity)
        _ = m ^ (5 / 8 : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
    linarith only [hmul, h58]
  have hδ_eq : δ_exp + (6 * (s : ℝ) * b₀ + 4 * (s : ℝ) + 2) = A * ((3 * (d : ℝ)) / 8) := by
    dsimp only [δ_exp]; ring
  -- Apply `KcSSE.bad_lt_half` to both `BadMinus` (for `M - 2 r^d`) and `BadPlus` (for `M + 2 r^d`)
  set BadMinus : Finset ℕ := (KcSSE.prsY Y).filter (fun r =>
    ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q + 2 * r ^ d = M ∧
      (p : ℝ) < (4 / 5 : ℝ) * (X : ℝ) ∧ (q : ℝ) < (4 / 5 : ℝ) * (X : ℝ))
  set BadPlus : Finset ℕ := (KcSSE.prsY Y).filter (fun r =>
    ¬ ∃ p' q' : ℕ, Nat.Prime p' ∧ Nat.Prime q' ∧ p' + q' = M + 2 * r ^ d ∧
      (p' : ℝ) < (4 / 5 : ℝ) * (X : ℝ) ∧ (q' : ℝ) < (4 / 5 : ℝ) * (X : ℝ))
  have hpow_inj : Function.Injective (fun r : ℕ => ((r ^ d : ℕ) : ℤ)) := by
    intro a b hab
    dsimp only at hab
    have habN : a ^ d = b ^ d := by exact_mod_cast hab
    exact Nat.pow_left_injective (by omega : d ≠ 0) habN
  have hneg_pow_inj : Function.Injective (fun r : ℕ => -((r ^ d : ℕ) : ℤ)) :=
    neg_injective.comp hpow_inj
  have hBM_lt : (BadMinus.card : ℝ) < ((KcSSE.prsY Y).card : ℝ) / 2 := by
    refine KcSSE.bad_lt_half hCsup_pos hCpp_pos hCm_pos hs1 hd_pos hd_le_2sR hA_pos hδ_eq hCsup hCpp
      rfl hm_pos hlogm_ge2 rfl hY_ge_400 hX2000 hMeven hH400 h4000H ha_lo hW'16 hW'X hM_lo hM_hi
      h2H_le_W' htail_small hpp_small hX_W'_ratio hlogX_le rfl hY2N_le hH_le_4Y (hprs Y hY_ge_Y0) hlog_gain
      (Finset.filter_subset _ _) (Finset.card_image_of_injective BadMinus hneg_pow_inj) ?_ ?_
      (KcSSE.moment_neg_shifts_eq BadMinus d (2 * s))
      (hm₀ Y2N hY2N_ge_m0 BadMinus ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
    · intro k hk
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
      have hrY : r ∈ Finset.Icc 1 Y2N := Finset.filter_subset _ _ (Finset.filter_subset _ _ hr)
      have hr_le : r ≤ Y2N := (Finset.mem_Icc.mp hrY).2
      have hrd : r ^ d ≤ Y2N ^ d := Nat.pow_le_pow_left hr_le d
      have h1 : (r ^ d : ℤ) ≤ (H : ℤ) := by exact_mod_cast (show r ^ d ≤ H by omega)
      omega
    · intro k hk
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
      have hno := (Finset.mem_filter.mp hr).2
      rintro ⟨p₁, p₂, hp₁, hp₂, hsum, hlt1, hlt2⟩
      exact hno ⟨p₁, p₂, hp₁, hp₂, by omega, hlt1, hlt2⟩
  have hBP_lt : (BadPlus.card : ℝ) < ((KcSSE.prsY Y).card : ℝ) / 2 := by
    refine KcSSE.bad_lt_half hCsup_pos hCpp_pos hCm_pos hs1 hd_pos hd_le_2sR hA_pos hδ_eq hCsup hCpp
      rfl hm_pos hlogm_ge2 rfl hY_ge_400 hX2000 hMeven hH400 h4000H ha_lo hW'16 hW'X hM_lo hM_hi
      h2H_le_W' htail_small hpp_small hX_W'_ratio hlogX_le rfl hY2N_le hH_le_4Y (hprs Y hY_ge_Y0) hlog_gain
      (Finset.filter_subset _ _) (Finset.card_image_of_injective BadPlus hpow_inj) ?_ ?_
      (KcSSE.moment_pos_shifts_eq BadPlus d (2 * s))
      (hm₀ Y2N hY2N_ge_m0 BadPlus ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
    · intro k hk
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
      have hrY : r ∈ Finset.Icc 1 Y2N := Finset.filter_subset _ _ (Finset.filter_subset _ _ hr)
      have hr_le : r ≤ Y2N := (Finset.mem_Icc.mp hrY).2
      have hrd : r ^ d ≤ Y2N ^ d := Nat.pow_le_pow_left hr_le d
      have h1 : (r ^ d : ℤ) ≤ (H : ℤ) := by exact_mod_cast (show r ^ d ≤ H by omega)
      omega
    · intro k hk
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
      have hno := (Finset.mem_filter.mp hr).2
      rintro ⟨p₁, p₂, hp₁, hp₂, hsum, hlt1, hlt2⟩
      exact hno ⟨p₁, p₂, hp₁, hp₂, by omega, hlt1, hlt2⟩
  -- Since `|BadMinus ∪ BadPlus| < |prsY Y|`, pick a good prime `r ∈ prsY Y`!
  have hunion_lt : (BadMinus ∪ BadPlus).card < (KcSSE.prsY Y).card := by
    have h1 : ((BadMinus ∪ BadPlus).card : ℝ) ≤ (BadMinus.card : ℝ) + (BadPlus.card : ℝ) := by
      exact_mod_cast Finset.card_union_le BadMinus BadPlus
    have h2 : ((BadMinus ∪ BadPlus).card : ℝ) < ((KcSSE.prsY Y).card : ℝ) := by
      linarith only [h1, hBM_lt, hBP_lt]
    exact_mod_cast h2
  obtain ⟨r, hr_prs, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
  have hr_notM : r ∉ BadMinus := fun h => hr_not (Finset.mem_union_left BadPlus h)
  have hr_notP : r ∉ BadPlus := fun h => hr_not (Finset.mem_union_right BadMinus h)
  have hr_mem := (Finset.mem_filter.mp hr_prs).2
  have hr_prime : Nat.Prime r := hr_mem.2.2
  have hr_le_2Y : (r : ℝ) ≤ 2 * Y := hr_mem.2.1
  have hr_Icc : r ≤ Y2N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr_prs).1).2
  have hrd_le_H : (r : ℝ) ^ d ≤ (H : ℝ) := by
    have h1 : r ^ d ≤ H := by
      have := Nat.pow_le_pow_left hr_Icc d; omega
    exact_mod_cast h1
  have hgoodM : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q + 2 * r ^ d = M ∧
      (p : ℝ) < (4 / 5 : ℝ) * (X : ℝ) ∧ (q : ℝ) < (4 / 5 : ℝ) * (X : ℝ) := by
    by_contra hno
    exact hr_notM (Finset.mem_filter.mpr ⟨hr_prs, hno⟩)
  have hgoodP : ∃ p' q' : ℕ, Nat.Prime p' ∧ Nat.Prime q' ∧ p' + q' = M + 2 * r ^ d ∧
      (p' : ℝ) < (4 / 5 : ℝ) * (X : ℝ) ∧ (q' : ℝ) < (4 / 5 : ℝ) * (X : ℝ) := by
    by_contra hno
    exact hr_notP (Finset.mem_filter.mpr ⟨hr_prs, hno⟩)
  obtain ⟨p, q, hp, hq, hsumM, hp_lt, hq_lt⟩ := hgoodM
  obtain ⟨p', q', hp', hq', hsumP, hp'_lt, hq'_lt⟩ := hgoodP
  have h45X_le : (4 / 5 : ℝ) * (X : ℝ) ≤ m / 2 + W' := by linarith only [hX_le]
  have hW'_bound : 3 * W' ≤ m / (Real.log m) ^ b₀ := by
    rw [hW'_eq]
    have hpos_den : 0 < (Real.log m) ^ b₀ := by positivity
    have : 3 * (m / (32 * (Real.log m) ^ b₀)) = (3 / 32 : ℝ) * (m / (Real.log m) ^ b₀) := by ring
    rw [this]
    nlinarith only [div_pos hm_pos hpos_den]
  have hsumM_R : (p : ℝ) + (q : ℝ) + 2 * (r : ℝ) ^ d = m := by dsimp only [m]; exact_mod_cast hsumM
  have hsumP_R : (p' : ℝ) + (q' : ℝ) = m + 2 * (r : ℝ) ^ d := by dsimp only [m]; exact_mod_cast hsumP
  have hdevM : |(p : ℝ) - (q : ℝ)| ≤ m / (Real.log m) ^ b₀ := by
    rw [abs_le]
    constructor <;> linarith only [hp_lt, hq_lt, h45X_le, hsumM_R, hrd_le_H, h2H_le_W', hW'_bound]
  have hdevP : |(p' : ℝ) - (q' : ℝ)| ≤ m / (Real.log m) ^ b₀ := by
    rw [abs_le]
    have hrd_nn : (0 : ℝ) ≤ (r : ℝ) ^ d := by positivity
    constructor <;> linarith only [hp'_lt, hq'_lt, h45X_le, hsumP_R, hrd_nn, hW'_bound, hW'_pos]
  have hrd_size : (r : ℝ) ^ d ≤ m ^ (8 / 33 + ε) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le_2Y d).trans h2Yd_le
  exact ⟨r, p, q, p', q', hr_prime, hp, hq, hp', hq', hrd_size, hsumM, hdevM, hsumP, hdevP⟩


