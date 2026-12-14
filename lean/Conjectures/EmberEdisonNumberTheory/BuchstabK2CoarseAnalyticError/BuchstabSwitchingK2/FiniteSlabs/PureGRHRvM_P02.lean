import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.RightHalfPlaneLandau
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.RectangleResidueMultiplicity
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PureGRHHadamard
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PureGRHZetaConvexity
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PureGRHRvM_P01

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.PureGRHRvM (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open Complex Set Filter Topology Metric MeasureTheory

open scoped BigOperators

noncomputable section

set_option maxHeartbeats 3000000 in
theorem riemannVonMangoldt_upper
    (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {T : ℝ} (hT : 17 ≤ T)
    (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
      (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) +
        (745 / 1000 : ℝ) * Real.log T + (89 / 10 : ℝ) := by
  classical

  obtain ⟨Z_loc, hZ_loc_iff, _, _, _, _⟩ := SmoothExplicitFormula.local_expansion_zeta_at_height T
  have hT'_exists : ∃ T' : ℝ, T < T' ∧ T' < T + 1 / 100 ∧
      ∀ s : ℂ, s.im = T' → xi s ≠ 0 := by
    have hinf : (Set.Ioo T (T + 1 / 100)).Infinite := Set.Ioo_infinite (by linarith)
    obtain ⟨T', hT'_oo, hT'_notMem⟩ := hinf.exists_notMem_finset (Z_loc.image Complex.im)
    refine ⟨T', hT'_oo.1, hT'_oo.2, fun s hsim hxi0 => hT'_notMem ?_⟩
    rcases (xi_eq_zero_iff_crit hRH s).mp hxi0 with ⟨hre, hs1, hzs⟩
    have hs_ball : s ∈ closedBall ((2 : ℂ) + (T : ℂ) * I) (29 / 16) := by
      rw [mem_closedBall, dist_eq_norm]
      have hsq : ‖s - ((2 : ℂ) + (T : ℂ) * I)‖ ^ 2 ≤ (29 / 16 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, sub_im, add_im, mul_im,
          show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num]
        rw [hre, hsim]
        nlinarith [hT'_oo.1, hT'_oo.2]
      nlinarith [norm_nonneg (s - ((2 : ℂ) + (T : ℂ) * I))]
    have hsZ : s ∈ Z_loc := (hZ_loc_iff s).mpr ⟨hs_ball, hs1, hzs⟩
    exact Finset.mem_image.mpr ⟨s, hsZ, hsim⟩
  obtain ⟨T', hT_lt_T', hT'_lt, hno_xi_T'⟩ := hT'_exists
  have hT'_ge17 : 17 ≤ T' := le_trans hT hT_lt_T'.le
  have hT'_pos : 0 < T' := by linarith

  let stripSpec := fun n : ℤ => SmoothExplicitFormula.local_expansion_zeta_at_height ((n : ℝ) + 1 / 2)
  let Z_strip : ℤ → Finset ℂ := fun n => (Classical.choose (stripSpec n)).filter
    (fun ρ => ρ.re = 1 / 2 ∧ -T' < ρ.im ∧ ρ.im < T')
  set N_band : ℤ := Int.ceil T' + 1
  let S_all : Finset ℂ := (Finset.Icc (-N_band) N_band).biUnion Z_strip
  have hS_all_iff : ∀ p : ℂ, p ∈ S_all ↔ (xi p = 0 ∧ -T' < p.im ∧ p.im < T') := by
    intro p
    constructor
    · intro hp
      rcases Finset.mem_biUnion.mp hp with ⟨n, _, hpn⟩
      rcases Finset.mem_filter.mp hpn with ⟨hpZ, hre, hlo, hhi⟩
      have hspec := (Classical.choose_spec (stripSpec n)).1 p |>.mp hpZ
      exact ⟨(xi_eq_zero_iff_crit hRH p).mpr ⟨hre, hspec.2.1, hspec.2.2⟩, hlo, hhi⟩
    · rintro ⟨hxi0, hlo, hhi⟩
      rcases (xi_eq_zero_iff_crit hRH p).mp hxi0 with ⟨hre, hp1, hzp⟩
      set n : ℤ := Int.floor p.im
      have hn_lo : (n : ℝ) ≤ p.im := Int.floor_le p.im
      have hn_hi : p.im < (n : ℝ) + 1 := Int.lt_floor_add_one p.im
      have hn_mem : n ∈ Finset.Icc (-N_band) N_band := by
        rw [Finset.mem_Icc]
        have hTceil : T' ≤ (Int.ceil T' : ℝ) := Int.le_ceil T'
        constructor
        · have : ((-N_band : ℤ) : ℝ) < (n : ℝ) + 1 := by
            push_cast [N_band]; linarith
          have : -N_band < n + 1 := by exact_mod_cast this
          lia
        · have : (n : ℝ) ≤ (N_band : ℝ) := by
            push_cast [N_band]; linarith
          exact_mod_cast this
      refine Finset.mem_biUnion.mpr ⟨n, hn_mem, Finset.mem_filter.mpr ⟨?_, hre, hlo, hhi⟩⟩
      refine ((Classical.choose_spec (stripSpec n)).1 p).mpr ⟨?_, hp1, hzp⟩
      rw [mem_closedBall, dist_eq_norm]
      have hsq : ‖p - ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 ≤ (29 / 16 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, sub_im, add_im, mul_im,
          show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num]
        rw [hre]
        nlinarith
      nlinarith [norm_nonneg (p - ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I))]

  let f : ℂ → ℂ := fun s => deriv xi s / xi s
  have hxi_ne_bd : ∀ s ∈ (Set.Icc (-3 / 2 : ℝ) (5 / 2) ×ℂ Set.Icc (-T') T') \ (S_all : Set ℂ),
      xi s ≠ 0 := by
    rintro s ⟨hsR, hsS⟩ hxi0
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hsR
    have hsim_ne_pos : s.im ≠ T' := fun h => hno_xi_T' s h hxi0
    have hsim_ne_neg : s.im ≠ -T' := fun h => by
      have hc : xi (starRingEnd ℂ s) = 0 := by rw [xi_conj, hxi0, map_zero]
      exact hno_xi_T' (starRingEnd ℂ s) (by simp [h]) hc
    have hlo : -T' < s.im := lt_of_le_of_ne hsR.2.1 hsim_ne_neg.symm
    have hhi : s.im < T' := lt_of_le_of_ne hsR.2.2 hsim_ne_pos
    exact hsS ((hS_all_iff s).mpr ⟨hxi0, hlo, hhi⟩)
  have hf_diff : DifferentiableOn ℂ f
      ((Set.Icc (-3 / 2 : ℝ) (5 / 2) ×ℂ Set.Icc (-T') T') \ (S_all : Set ℂ)) := by
    intro s hs
    have han : AnalyticAt ℂ xi s := differentiable_xi.analyticAt s
    exact (han.deriv.differentiableAt.fun_div han.differentiableAt (hxi_ne_bd s hs)).differentiableWithinAt
  have hpoles : ∀ p ∈ S_all, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝[≠] p, f s = ((analyticOrderNatAt xi p : ℕ) : ℂ) / (s - p) + g s := by
    intro p _
    have hnotz : ¬ ∀ᶠ s in 𝓝 p, xi s = 0 := by
      intro hq
      have h0 := (differentiable_xi.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ p) hq (mem_univ (1 : ℂ))
      rw [xi_one] at h0; exact one_ne_zero h0
    obtain ⟨g, hg, hfg⟩ := SmoothExplicitFormula.logDeriv_eq_order_div_add_analytic xi p
      (differentiable_xi.analyticAt p) hnotz
    exact ⟨g, hg, hfg.mono fun s hs => hs.2⟩
  have hres := SmoothExplicitFormula.residue_rectangle_simple_poles f (-3 / 2) (5 / 2) (-T') T'
    S_all (fun p => ((analyticOrderNatAt xi p : ℕ) : ℂ))
    (by norm_num) (by linarith)
    (fun p hp => by
      rcases (hS_all_iff p).mp hp with ⟨hxi0, hlo, hhi⟩
      have hre := ((xi_eq_zero_iff_crit hRH p).mp hxi0).1
      rw [hre]; exact ⟨by norm_num, by norm_num, hlo, hhi⟩)
    hf_diff hpoles

  have hf_cont_ver : ContinuousOn (fun y : ℝ => f ((5 / 2 : ℂ) + (y : ℂ) * I)) (Set.uIcc (-T') T') := by
    refine ContinuousOn.comp hf_diff.continuousOn
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    refine ⟨?_, fun hp => ?_⟩
    · rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc]; simp [hy.1, hy.2]; norm_num
    · have hre := ((xi_eq_zero_iff_crit hRH _).mp ((hS_all_iff _).mp hp).1).1
      simp at hre; norm_num at hre
  have hf_cont_hor : ContinuousOn (fun x : ℝ => f ((x : ℂ) + (T' : ℂ) * I))
      (Set.uIcc (-3 / 2 : ℝ) (5 / 2)) := by
    refine ContinuousOn.comp hf_diff.continuousOn
      (Complex.continuous_ofReal.add continuous_const).continuousOn ?_
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    refine ⟨?_, fun hp => ?_⟩
    · rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc]; simp [hx.1, hx.2, hT'_pos.le]
    · have hhi := ((hS_all_iff _).mp hp).2.2
      simp at hhi

  have hf_one_sub : ∀ s : ℂ, f (1 - s) = -f s := fun s => by
    dsimp [f]; rw [← xi_neg_logDeriv_eq_one_sub]
  have hf_conj : ∀ s : ℂ, f (starRingEnd ℂ s) = starRingEnd ℂ (f s) := fun s =>
    xi_logDeriv_conj s

  have hver_left : ∫ y in (-T')..T', f (((-3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) =
      -(∫ y in (-T')..T', f (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    have hcongr : ∀ y : ℝ, f (((-3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) =
        -f (((5 / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) := by
      intro y
      have heq : (((-3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) = 1 - (((5 / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) := by
        apply Complex.ext
        · simp; norm_num
        · simp
      rw [heq, hf_one_sub]
    rw [intervalIntegral.integral_congr fun y _ => hcongr y, intervalIntegral.integral_neg]
    have hcomp := intervalIntegral.integral_comp_neg
      (fun y : ℝ => f (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) (a := -T') (b := T')
    simp only [neg_neg] at hcomp
    exact congrArg Neg.neg hcomp

  have hver_fold : (∫ y in (-T')..T', f (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * I)).re =
      2 * ∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re := by
    have h52 : (((5 / 2 : ℝ) : ℂ)) = (5 / 2 : ℂ) := by norm_num
    rw [h52]
    have hint1 : IntervalIntegrable (fun y : ℝ => f ((5 / 2 : ℂ) + (y : ℂ) * I)) volume (-T') 0 :=
      (hf_cont_ver.mono (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, hT'_pos.le⟩))).intervalIntegrable
    have hint2 : IntervalIntegrable (fun y : ℝ => f ((5 / 2 : ℂ) + (y : ℂ) * I)) volume 0 T' :=
      (hf_cont_ver.mono (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, hT'_pos.le⟩)
        (Set.right_mem_uIcc))).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, Complex.add_re]
    have hneg : ∫ y in (-T')..(0 : ℝ), f ((5 / 2 : ℂ) + (y : ℂ) * I) =
        ∫ y in (0 : ℝ)..T', starRingEnd ℂ (f ((5 / 2 : ℂ) + (y : ℂ) * I)) := by
      have h1 := intervalIntegral.integral_comp_neg (fun y : ℝ => f ((5 / 2 : ℂ) + (y : ℂ) * I))
        (a := 0) (b := T')
      simp only [neg_zero] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have hc : (5 / 2 : ℂ) + ((-y : ℝ) : ℂ) * I = starRingEnd ℂ ((5 / 2 : ℂ) + (y : ℂ) * I) := by
        simp [map_div₀, map_ofNat]
      rw [hc, hf_conj]
    rw [hneg]
    have hre1 : (∫ y in (0 : ℝ)..T', starRingEnd ℂ (f ((5 / 2 : ℂ) + (y : ℂ) * I))).re =
        ∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re := by
      have hint_c : IntervalIntegrable (fun y : ℝ => starRingEnd ℂ (f ((5 / 2 : ℂ) + (y : ℂ) * I)))
          volume 0 T' :=
        (Complex.continuous_conj.comp_continuousOn
          (hf_cont_ver.mono (Set.uIcc_subset_uIcc
            (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, hT'_pos.le⟩)
            (Set.right_mem_uIcc)))).intervalIntegrable
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_c]
      exact intervalIntegral.integral_congr fun y _ => by simp
    have hre2 : (∫ y in (0 : ℝ)..T', f ((5 / 2 : ℂ) + (y : ℂ) * I)).re =
        ∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint2]
      rfl
    rw [hre1, hre2]; ring

  have hhor_fold : ((∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), f ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
      (∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), f ((x : ℂ) + (T' : ℂ) * I))).im =
      -4 * ∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im := by
    have hbot : ∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), f ((x : ℂ) + ((-T' : ℝ) : ℂ) * I) =
        ∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), starRingEnd ℂ (f ((x : ℂ) + (T' : ℂ) * I)) :=
      intervalIntegral.integral_congr fun x _ => by
        have hc : (x : ℂ) + ((-T' : ℝ) : ℂ) * I = starRingEnd ℂ ((x : ℂ) + (T' : ℂ) * I) := by
          apply Complex.ext <;> simp
        rw [hc, hf_conj]
    rw [hbot, Complex.sub_im]
    have him1 : (∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), starRingEnd ℂ (f ((x : ℂ) + (T' : ℂ) * I))).im =
        -(∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im) := by
      have hint_hc : IntervalIntegrable (fun x : ℝ => starRingEnd ℂ (f ((x : ℂ) + (T' : ℂ) * I)))
          volume (-3 / 2) (5 / 2) :=
        (Complex.continuous_conj.comp_continuousOn hf_cont_hor).intervalIntegrable
      rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint_hc,
        ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun x _ => by simp
    have him2 : (∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), f ((x : ℂ) + (T' : ℂ) * I)).im =
        ∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im := by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hf_cont_hor.intervalIntegrable]
      rfl
    rw [him1, him2]
    have hint_im1 : IntervalIntegrable (fun x : ℝ => (f ((x : ℂ) + (T' : ℂ) * I)).im) volume (-3 / 2) (1 / 2) :=
      (Complex.continuous_im.comp_continuousOn
        (hf_cont_hor.mono (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (by rw [Set.uIcc_of_le (by norm_num)]; norm_num)))).intervalIntegrable
    have hint_im2 : IntervalIntegrable (fun x : ℝ => (f ((x : ℂ) + (T' : ℂ) * I)).im) volume (1 / 2) (5 / 2) :=
      (Complex.continuous_im.comp_continuousOn
        (hf_cont_hor.mono (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le (by norm_num)]; norm_num) Set.right_mem_uIcc))).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_im1 hint_im2]
    have hsym : ∫ x in (-3 / 2 : ℝ)..(1 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im =
        ∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun x : ℝ => (f ((x : ℂ) + (T' : ℂ) * I)).im) (1 : ℝ) (a := -3 / 2) (b := 1 / 2)
      have ha_eq : (1 : ℝ) - (-3 / 2) = 5 / 2 := by norm_num
      have hb_eq : (1 : ℝ) - (1 / 2) = 1 / 2 := by norm_num
      rw [ha_eq, hb_eq] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have heq : ((1 - x : ℝ) : ℂ) + (T' : ℂ) * I =
          starRingEnd ℂ (1 - ((x : ℂ) + (T' : ℂ) * I)) := by
        apply Complex.ext <;> simp
      rw [heq, hf_conj, hf_one_sub, Complex.conj_im, Complex.neg_im, neg_neg]
    rw [hsym]; ring

  have hsum_all_eq : ∑ p ∈ S_all, (analyticOrderNatAt xi p : ℝ) =
      (2 / Real.pi) *
        ((∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re) -
          (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im)) := by
    have him := congrArg Complex.im hres
    dsimp only [SmoothExplicitFormula.rectBdInt] at him
    rw [hver_left] at him
    have hsimp_lhs :
        ((∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), f ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), f ((x : ℂ) + (T' : ℂ) * I)) +
          I * (∫ y in (-T')..T', f (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) -
          I * -(∫ y in (-T')..T', f (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * I))).im =
        4 * ((∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re) -
          (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im)) := by
      have hrearr :
          ((∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), f ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
            (∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), f ((x : ℂ) + (T' : ℂ) * I)) +
            I * (∫ y in (-T')..T', f (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) -
            I * -(∫ y in (-T')..T', f (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) =
          ((∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), f ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
            (∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), f ((x : ℂ) + (T' : ℂ) * I))) +
            2 * (I * (∫ y in (-T')..T', f (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) := by ring
      rw [hrearr, Complex.add_im, hhor_fold, show (2 * (I * ∫ y in (-T')..T',
        f (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * I))).im =
        2 * (∫ y in (-T')..T', f (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * I)).re by simp, hver_fold]
      ring
    have hsimp_rhs : (2 * (Real.pi : ℂ) * I * ∑ p ∈ S_all, ((analyticOrderNatAt xi p : ℕ) : ℂ)).im =
        2 * Real.pi * ∑ p ∈ S_all, (analyticOrderNatAt xi p : ℝ) := by
      have hsum_cast : (∑ p ∈ S_all, ((analyticOrderNatAt xi p : ℕ) : ℂ)) =
          ((∑ p ∈ S_all, (analyticOrderNatAt xi p : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hsum_cast]
      simp [mul_assoc]
    rw [hsimp_lhs, hsimp_rhs] at him
    have hmul : (2 / Real.pi) *
        ((∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re) -
          (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im)) =
        (2 * ((∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re) -
          (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im))) / Real.pi := by ring
    rw [hmul, eq_div_iff Real.pi_pos.ne']
    linarith

  have hS_sub : S ⊆ S_all := by
    intro ρ hρ
    rcases hS ρ hρ with ⟨hre, him0, himT, hz⟩
    have hρ1 : ρ ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    exact (hS_all_iff ρ).mpr ⟨(xi_eq_zero_iff_crit hRH ρ).mpr ⟨hre, hρ1, hz⟩,
      by linarith, lt_of_le_of_lt himT hT_lt_T'⟩
  have hSc_sub : S.image (starRingEnd ℂ) ⊆ S_all := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨ρ, hρ, rfl⟩
    rcases hS ρ hρ with ⟨hre, him0, himT, hz⟩
    have hρ1 : ρ ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have hxi0 : xi ρ = 0 := (xi_eq_zero_iff_crit hRH ρ).mpr ⟨hre, hρ1, hz⟩
    exact (hS_all_iff _).mpr ⟨by rw [xi_conj, hxi0, map_zero],
      by simp; linarith, by simp; linarith⟩
  have hdisj : Disjoint S (S.image (starRingEnd ℂ)) := by
    rw [Finset.disjoint_left]
    intro ρ hρ hρc
    rcases Finset.mem_image.mp hρc with ⟨q, hq, hqeq⟩
    have h1 := (hS ρ hρ).2.1
    have h2 := (hS q hq).2.1
    have him := congrArg Complex.im hqeq
    simp at him; linarith
  have hsum_Sc : ∑ q ∈ S.image (starRingEnd ℂ), (analyticOrderNatAt xi q : ℝ) =
      ∑ ρ ∈ S, (analyticOrderNatAt xi ρ : ℝ) := by
    rw [Finset.sum_image fun a _ b _ h => by simpa using congrArg (starRingEnd ℂ) h]
    exact Finset.sum_congr rfl fun ρ _ => by rw [analyticOrderNatAt_xi_conj]
  have hS_le_half : ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
      (1 / Real.pi) *
        ((∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re) -
          (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im)) := by
    have heq_ord : ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) =
        ∑ ρ ∈ S, (analyticOrderNatAt xi ρ : ℝ) :=
      Finset.sum_congr rfl fun ρ hρ => by rw [analyticOrderNatAt_xi_eq_zeta (hS ρ hρ).1]
    have hle_all : ∑ ρ ∈ S ∪ S.image (starRingEnd ℂ), (analyticOrderNatAt xi ρ : ℝ) ≤
        ∑ p ∈ S_all, (analyticOrderNatAt xi p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hS_sub hSc_sub)
        fun _ _ _ => Nat.cast_nonneg _
    rw [Finset.sum_union hdisj, hsum_Sc, hsum_all_eq] at hle_all
    have hmul2 : (2 / Real.pi) *
        ((∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re) -
          (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im)) =
        2 * ((1 / Real.pi) *
          ((∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re) -
            (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im))) := by ring
    rw [heq_ord]; linarith

  have hnozero_hor : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (5 / 2), riemannZeta ((x : ℂ) + (T' : ℂ) * I) ≠ 0 := by
    intro x hx hz0
    have hne1 : (x : ℂ) + (T' : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have hne0 : (x : ℂ) + (T' : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have hxi0 : xi ((x : ℂ) + (T' : ℂ) * I) = 0 := by
      rw [xi_eq_mul_riemannZeta_of_re_gt_neg_two (by simp; linarith [hx.1]) hne0 hne1, hz0, zero_mul]
    exact hno_xi_T' ((x : ℂ) + (T' : ℂ) * I) (by simp) hxi0
  have hnozero_ver : ∀ y : ℝ, riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I) ≠ 0 := fun y h => by
    have hre := re_riemannZeta_of_re_ge_five_halves (s := (5 / 2 : ℂ) + (y : ℂ) * I)
      (by simp)
    rw [h, Complex.zero_re] at hre; norm_num at hre
  have hver_split : ∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re =
      (∫ y in (0 : ℝ)..T', (deriv riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I) /
        riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I)).re) +
      (∫ y in (0 : ℝ)..T', ((1 : ℂ) / ((5 / 2 : ℂ) + (y : ℂ) * I) +
        1 / ((5 / 2 : ℂ) + (y : ℂ) * I - 1)).re) +
      (∫ y in (0 : ℝ)..T', (deriv Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I) /
        Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I)).re) := by
    have hpt : ∀ y ∈ Set.uIcc (0 : ℝ) T',
        (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re =
          (deriv riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I)).re +
          ((1 : ℂ) / ((5 / 2 : ℂ) + (y : ℂ) * I) +
            1 / ((5 / 2 : ℂ) + (y : ℂ) * I - 1)).re +
          (deriv Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I) /
            Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I)).re := by
      intro y _
      have hne0 : (5 / 2 : ℂ) + (y : ℂ) * I ≠ 0 := Complex.ne_zero_of_re_pos (by simp)
      have hne1 : (5 / 2 : ℂ) + (y : ℂ) * I ≠ 1 := fun h => by
        have := congrArg Complex.re h; simp at this; norm_num at this
      have heq := xi_logDeriv_eq_of_re_gt_neg_two (by simp; norm_num) hne0 hne1 (hnozero_ver y)
      dsimp [f]; rw [heq]
      simp only [Complex.add_re]; ring
    have hi_z : IntervalIntegrable (fun y : ℝ =>
        (deriv riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I) /
          riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I)).re) volume 0 T' := by
      have han : AnalyticOnNhd ℂ riemannZeta {s : ℂ | s ≠ 1} := fun s hs => analyticAt_riemannZeta hs
      have hline : Continuous (fun y : ℝ => (5 / 2 : ℂ) + (y : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hne1 : ∀ y : ℝ, (5 / 2 : ℂ) + (y : ℂ) * I ≠ 1 := fun y h => by
        have := congrArg Complex.re h; simp at this; norm_num at this
      have hcd : ContinuousOn (deriv riemannZeta) {s : ℂ | s ≠ 1} :=
        fun s hs => (han s hs).deriv.continuousAt.continuousWithinAt
      have hcz : ContinuousOn riemannZeta {s : ℂ | s ≠ 1} :=
        fun s hs => (han s hs).continuousAt.continuousWithinAt
      exact (Complex.continuous_re.comp
        ((hcd.comp_continuous hline hne1).div (hcz.comp_continuous hline hne1)
          hnozero_ver)).intervalIntegrable _ _
    have hi_r : IntervalIntegrable (fun y : ℝ =>
        ((1 : ℂ) / ((5 / 2 : ℂ) + (y : ℂ) * I) +
          1 / ((5 / 2 : ℂ) + (y : ℂ) * I - 1)).re) volume 0 T' := by
      have hline : Continuous (fun y : ℝ => (5 / 2 : ℂ) + (y : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact (Complex.continuous_re.comp
        ((continuous_const.div hline fun y => Complex.ne_zero_of_re_pos (by simp)).add
          (continuous_const.div (hline.sub continuous_const) fun y =>
            Complex.ne_zero_of_re_pos (by simp; norm_num)))).intervalIntegrable _ _
    have hi_g : IntervalIntegrable (fun y : ℝ =>
        (deriv Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I) /
          Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I)).re) volume 0 T' := by
      have hcongr : (fun y : ℝ => (deriv Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I) /
          Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I)).re) = fun y : ℝ =>
          -(Real.log Real.pi) / 2 + (1 / 2 : ℝ) *
            (Complex.digamma (((5 / 2 : ℂ) + (y : ℂ) * I) / 2)).re :=
        funext fun y => by
          rw [logDeriv_Gammaℝ_of_re_gt_neg_two (by simp; norm_num)
            (Complex.ne_zero_of_re_pos (by simp))]; simp
      rw [hcongr]
      have hcd : Continuous (fun y : ℝ => Complex.digamma (((5 / 2 : ℂ) + (y : ℂ) * I) / 2)) :=
        differentiableOn_digamma_rightHalf_rvm.continuousOn.comp_continuous
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).div_const 2)
          fun y => by change 0 < (((5 / 2 : ℂ) + (y : ℂ) * I) / 2).re; simp
      exact (continuous_const.add (continuous_const.mul (Complex.continuous_re.comp hcd))).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_add (hi_z.add hi_r) hi_g,
      intervalIntegral.integral_add hi_z hi_r]
  have hhor_split : ∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im =
      (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (deriv riemannZeta ((x : ℂ) + (T' : ℂ) * I) /
        riemannZeta ((x : ℂ) + (T' : ℂ) * I)).im) +
      (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), ((1 : ℂ) / ((x : ℂ) + (T' : ℂ) * I) +
        1 / ((x : ℂ) + (T' : ℂ) * I - 1)).im) +
      (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (deriv Gammaℝ ((x : ℂ) + (T' : ℂ) * I) /
        Gammaℝ ((x : ℂ) + (T' : ℂ) * I)).im) := by
    have hpt : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) (5 / 2),
        (f ((x : ℂ) + (T' : ℂ) * I)).im =
          (deriv riemannZeta ((x : ℂ) + (T' : ℂ) * I) /
            riemannZeta ((x : ℂ) + (T' : ℂ) * I)).im +
          ((1 : ℂ) / ((x : ℂ) + (T' : ℂ) * I) +
            1 / ((x : ℂ) + (T' : ℂ) * I - 1)).im +
          (deriv Gammaℝ ((x : ℂ) + (T' : ℂ) * I) /
            Gammaℝ ((x : ℂ) + (T' : ℂ) * I)).im := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have hne0 : (x : ℂ) + (T' : ℂ) * I ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hne1 : (x : ℂ) + (T' : ℂ) * I ≠ 1 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have heq := xi_logDeriv_eq_of_re_gt_neg_two (by simp; linarith [hx.1]) hne0 hne1 (hnozero_hor x hx)
      dsimp [f]; rw [heq]; simp only [Complex.add_im]; ring
    have hi_z : IntervalIntegrable (fun x : ℝ =>
        (deriv riemannZeta ((x : ℂ) + (T' : ℂ) * I) /
          riemannZeta ((x : ℂ) + (T' : ℂ) * I)).im) volume (1 / 2) (5 / 2) := by
      have han : AnalyticOnNhd ℂ riemannZeta {s : ℂ | s ≠ 1} := fun s hs => analyticAt_riemannZeta hs
      have hline : Continuous (fun x : ℝ => (x : ℂ) + (T' : ℂ) * I) :=
        Complex.continuous_ofReal.add continuous_const
      have hne1 : ∀ x : ℝ, (x : ℂ) + (T' : ℂ) * I ≠ 1 := fun x h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hcd : ContinuousOn (deriv riemannZeta) {s : ℂ | s ≠ 1} :=
        fun s hs => (han s hs).deriv.continuousAt.continuousWithinAt
      have hcz : ContinuousOn riemannZeta {s : ℂ | s ≠ 1} :=
        fun s hs => (han s hs).continuousAt.continuousWithinAt
      refine (Complex.continuous_im.comp_continuousOn ?_).intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num)]
      exact (hcd.comp_continuous hline hne1).continuousOn.div
        (hcz.comp_continuous hline hne1).continuousOn hnozero_hor
    have hi_r : IntervalIntegrable (fun x : ℝ =>
        ((1 : ℂ) / ((x : ℂ) + (T' : ℂ) * I) +
          1 / ((x : ℂ) + (T' : ℂ) * I - 1)).im) volume (1 / 2) (5 / 2) := by
      have hline : Continuous (fun x : ℝ => (x : ℂ) + (T' : ℂ) * I) :=
        Complex.continuous_ofReal.add continuous_const
      exact (Complex.continuous_im.comp
        ((continuous_const.div hline fun x h => by have := congrArg Complex.im h; simp at this; linarith).add
          (continuous_const.div (hline.sub continuous_const) fun x h => by
            have := congrArg Complex.im h; simp at this; linarith))).intervalIntegrable _ _
    have hi_g : IntervalIntegrable (fun x : ℝ =>
        (deriv Gammaℝ ((x : ℂ) + (T' : ℂ) * I) /
          Gammaℝ ((x : ℂ) + (T' : ℂ) * I)).im) volume (1 / 2) (5 / 2) := by
      have hcongr : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) (5 / 2),
          (deriv Gammaℝ ((x : ℂ) + (T' : ℂ) * I) / Gammaℝ ((x : ℂ) + (T' : ℂ) * I)).im =
            (1 / 2 : ℝ) * (Complex.digamma (((x : ℂ) + (T' : ℂ) * I) / 2)).im := by
        intro x hx
        rw [Set.uIcc_of_le (by norm_num)] at hx
        rw [logDeriv_Gammaℝ_of_re_gt_neg_two (by simp; linarith [hx.1])
          (fun h => by have := congrArg Complex.im h; simp at this; linarith)]
        simp
      refine (ContinuousOn.congr (f := fun x : ℝ =>
        (1 / 2 : ℝ) * (Complex.digamma (((x : ℂ) + (T' : ℂ) * I) / 2)).im) ?_ hcongr).intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num)]
      exact continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
        (differentiableOn_digamma_rightHalf_rvm.continuousOn.comp
          ((Complex.continuous_ofReal.add continuous_const).div_const 2).continuousOn
          fun x hx => by change 0 < (((x : ℂ) + (T' : ℂ) * I) / 2).re; simp; linarith [hx.1]))
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_add (hi_z.add hi_r) hi_g,
      intervalIntegral.integral_add hi_z hi_r]

  have hhor_Gamma_nn : 0 ≤ ∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ),
      (deriv Gammaℝ ((x : ℂ) + (T' : ℂ) * I) / Gammaℝ ((x : ℂ) + (T' : ℂ) * I)).im := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun x hx => ?_
    rw [logDeriv_Gammaℝ_of_re_gt_neg_two (by simp; linarith [hx.1])
      (fun h => by have := congrArg Complex.im h; simp at this; linarith)]
    simp only [Complex.add_im, Complex.neg_im, Complex.div_ofNat_im, Complex.ofReal_im,
      neg_zero, zero_div, zero_add,
      show ((1 / 2 : ℂ) * Complex.digamma (((x : ℂ) + (T' : ℂ) * I) / 2)).im =
        (1 / 2 : ℝ) * (Complex.digamma (((x : ℂ) + (T' : ℂ) * I) / 2)).im by simp]
    have hpos := im_digamma_pos_of_pos
      (z := ((x : ℂ) + (T' : ℂ) * I) / 2)
      (by simp; linarith [hx.1]) (by simp; linarith)
    linarith

  have h1 := integral_re_logDeriv_Gammaℝ_five_halves_le hT'_ge17
  have h2 := integral_re_logDeriv_zeta_five_halves_le hT'_pos.le
  have h3 := integral_rat_edges_five_halves_le hT'_ge17
  have h4 := backlund_zeta_horizontal_le hT'_ge17 hnozero_hor
  have hT'_bound : ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
      (T' / (2 * Real.pi)) * Real.log (T' / (2 * Real.pi * Real.exp 1)) +
        (740 / 1000 : ℝ) * Real.log T' + 877 / 100 := by
    rw [hver_split, hhor_split] at hS_le_half
    have hdrop : (0 : ℝ) ≤ (1 / Real.pi) * ∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        (deriv Gammaℝ ((x : ℂ) + (T' : ℂ) * I) / Gammaℝ ((x : ℂ) + (T' : ℂ) * I)).im :=
      mul_nonneg (by positivity) hhor_Gamma_nn
    linarith
  exact hT'_bound.trans (rvm_transfer_bump hT hT_lt_T' hT'_lt)

end

end BuchstabSwitchingK2.FiniteSlabs
