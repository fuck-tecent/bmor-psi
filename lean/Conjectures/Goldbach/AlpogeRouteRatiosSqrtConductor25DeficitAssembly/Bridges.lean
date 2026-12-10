import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConductor25DeficitAssembly.Core
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityExterior
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMainBarnesConvolution
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinReflectedTail
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEnvelope
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.BarnesAssembly

namespace Cond25Assembly
noncomputable section

open scoped Classical Topology BigOperators
open Complex Real Set Filter Metric MeasureTheory Finset

/-! ### Section 4: Bridge 2 — Mixed derivative of F -/

set_option maxHeartbeats 800000 in
lemma mixed_F_eq (hGRH : GouRatioBounds.GRH) (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) (s t : ℂ) (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η) :
    let F_loc := fun u v : ℂ =>
      let a := s + u
      let b := t + v
      WC s t * (GouParityRecovery.parityRatio q a b s t -
        ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
          GouDirectKernelBound.directPiece q a b s t -
        GouResidualIdentification.reflectedPiece q a b s t)
    deriv (fun v : ℂ => deriv (fun u : ℂ => F_loc u v) 0) 0 =
      WC s t * (GouLogDerivative.logRatioSum q s t -
        ΔC q * PC q (s + t) -
        GouMainParity.signedH q s t * GouReflectedKernel.kernel q s t) := by
  intro F_loc
  have hq1 : 1 < q := by omega
  have h1 := GouLogDerivative.parity_mixed_hasDerivAt q hq1 s t
  have h2 := (directPiece_mixed_hasDerivAt q hη hη1 s t hs ht).const_mul
    ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ))
  have h3 := GouReflectedKernel.reflected_mixed_hasDerivAt q hη hη1 s t hs ht
  have hall := ((h1.sub h2).sub h3).const_mul (WC s t)
  have heq : (fun v : ℂ => deriv (fun u : ℂ => F_loc u v) 0) =ᶠ[𝓝 0]
      (fun v : ℂ => WC s t * (
        deriv (fun u : ℂ => GouParityRecovery.parityRatio q (s + u) (t + v) s t) 0 -
        ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
          deriv (fun u : ℂ => GouDirectKernelBound.directPiece q (s + u) (t + v) s t) 0 -
        deriv (fun u : ℂ => GouResidualIdentification.reflectedPiece q (s + u) (t + v) s t) 0)) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (show 0 < η / 4 by positivity)] with v hv
    have hvn : ‖v‖ ≤ η / 4 := (by simpa [mem_ball, dist_zero_right] using hv : ‖v‖ < η / 4).le
    have hp : DifferentiableAt ℂ (fun u : ℂ => GouParityRecovery.parityRatio q (s + u) (t + v) s t) 0 :=
      (GouLogDerivative.parity_curve_diff q hq1 (U := univ)
        ((differentiableOn_const s).add differentiableOn_id) (differentiableOn_const (t + v)) s t).differentiableAt (by simp)
    have hd : DifferentiableAt ℂ (fun u : ℂ => GouDirectKernelBound.directPiece q (s + u) (t + v) s t) 0 := by
      have hdiff : DifferentiableOn ℂ (fun u : ℂ =>
          GouDirectKernelBound.directPiece q (s + u) (t + v) s t) (ball 0 (η / 4)) := by
        have hZ : DifferentiableOn ℂ (fun u : ℂ => GouMainAnalytic.Z q ((s + u) + (t + v))) (ball 0 (η / 4)) := by
          intro u hu
          have hun : ‖u‖ ≤ η / 4 := (by simpa [mem_ball, dist_zero_right] using hu : ‖u‖ < η / 4).le
          have hsu := GouDiskBounds.shift_geometry hη hη1 hs hun
          have htv := GouDiskBounds.shift_geometry hη hη1 ht hvn
          have hne : (s + u) + (t + v) ≠ 1 := by
            intro he; have hh := congrArg Complex.re he
            have hsu_re : 1 / 2 + 3 * η / 4 ≤ s.re + u.re := by simpa [Complex.add_re] using hsu.2.1.1
            have htv_re : 1 / 2 + 3 * η / 4 ≤ t.re + v.re := by simpa [Complex.add_re] using htv.2.1.1
            simp only [Complex.add_re, Complex.one_re] at hh
            linarith
          have hlin : DifferentiableWithinAt ℂ (fun u : ℂ => (s + u) + (t + v)) (ball 0 (η / 4)) u :=
            ((differentiableWithinAt_const s).add differentiableWithinAt_id).add (differentiableWithinAt_const (t + v))
          have hZ1 : DifferentiableWithinAt ℂ (fun u : ℂ => riemannZeta ((s + u) + (t + v))) (ball 0 (η / 4)) u :=
            (differentiableAt_riemannZeta hne).comp_differentiableWithinAt u hlin
          have hZ2 : DifferentiableWithinAt ℂ (fun u : ℂ => GouReciprocalKernel.finiteEuler q ((s + u) + (t + v))) (ball 0 (η / 4)) u :=
            DifferentiableAt.comp_differentiableWithinAt (g := GouReciprocalKernel.finiteEuler q)
              (f := fun u : ℂ => (s + u) + (t + v)) u
              (GouReciprocalKernel.finiteEuler_diff q ((s + u) + (t + v))) hlin
          change DifferentiableWithinAt ℂ
            (fun u : ℂ => riemannZeta ((s + u) + (t + v)) * GouReciprocalKernel.finiteEuler q ((s + u) + (t + v)))
            (ball 0 (η / 4)) u
          exact hZ1.mul hZ2
        have hB : DifferentiableOn ℂ (fun u : ℂ => GouMainAnalytic.B q (s + u) (t + v) s t) (ball 0 (η / 4)) := by
          apply GouMainAnalytic.B_curve_diff hGRH q isOpen_ball
            ((differentiableOn_const s).add differentiableOn_id) (differentiableOn_const (t + v))
          · intro u hu
            have hsu := GouDiskBounds.shift_geometry hη hη1 hs
              (by simpa [mem_ball, dist_zero_right] using hu : ‖u‖ < η / 4).le
            change 3 / 4 ≤ ((s + u) + t).re
            rw [Complex.add_re]; linarith [hsu.1.1, ht]
          · intro u _
            have htv := GouDiskBounds.shift_geometry hη hη1 ht hvn
            change 3 / 4 ≤ ((t + v) + s).re
            rw [Complex.add_re]; linarith [htv.1.1, hs]
          · rw [Complex.add_re]; linarith
        unfold GouDirectKernelBound.directPiece
        exact hZ.mul hB
      exact hdiff.differentiableAt (ball_mem_nhds _ (by positivity))
    have hr : DifferentiableAt ℂ (fun u : ℂ => GouResidualIdentification.reflectedPiece q (s + u) (t + v) s t) 0 := by
      have hdiff : DifferentiableOn ℂ (fun u : ℂ =>
          GouResidualIdentification.reflectedPiece q (s + u) (t + v) s t) (ball 0 (η / 4)) := by
        apply GouResidualIdentification.reflected_curve_diff hGRH q hη hη1 isOpen_ball
          ((differentiableOn_const s).add differentiableOn_id) (differentiableOn_const (t + v))
        · intro u hu
          exact (GouDiskBounds.shift_geometry hη hη1 hs
            (by simpa [mem_ball, dist_zero_right] using hu : ‖u‖ < η / 4).le).2.1
        · intro _ _
          exact (GouDiskBounds.shift_geometry hη hη1 ht hvn).2.1
        · exact hs
        · exact ht
      exact hdiff.differentiableAt (ball_mem_nhds _ (by positivity))
    have hhd : HasDerivAt (fun u : ℂ => F_loc u v)
        (WC s t * (
          deriv (fun u : ℂ => GouParityRecovery.parityRatio q (s + u) (t + v) s t) 0 -
          ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
            deriv (fun u : ℂ => GouDirectKernelBound.directPiece q (s + u) (t + v) s t) 0 -
          deriv (fun u : ℂ => GouResidualIdentification.reflectedPiece q (s + u) (t + v) s t) 0)) 0 := by
      dsimp only [F_loc]
      exact (((hp.hasDerivAt.sub (hd.hasDerivAt.const_mul _)).sub hr.hasDerivAt).const_mul (WC s t))
    exact hhd.deriv
  have hg := hall.congr_of_eventuallyEq heq
  rw [hg.deriv, ← delta_eq_parity_sub q]

/-! ### Section 5: Bridge 3 — Reflected parity algebraic identity -/

lemma sumX_eq (q : ℕ) [NeZero q] (s t : ℂ)
    (hs0 : 0 < s.re) (hs1 : s.re < 1) (ht0 : 0 < t.re) (ht1 : t.re < 1) :
    GouWeightedDecay.sumX q s t =
      (q : ℂ) ^ (-(s + t - 1)) * Complex.Gammaℂ (1 - t) * Complex.Gammaℂ (1 - s) *
        Complex.cos ((Real.pi : ℂ) * (s - t) / 2) := by
  have ha : 0 < (1 - t).re := by simp; linarith
  have ha1 : (1 - t).re < 1 := by simp; linarith
  have hb : 0 < (1 - s).re := by simp; linarith
  have hb1 : (1 - s).re < 1 := by simp; linarith
  have h0 := GouMainParity.h_eq_reflected_X q 0 (1 - t) (1 - s) ha ha1 hb hb1
  have h1 := GouMainParity.h_eq_reflected_X q 1 (1 - t) (1 - s) ha ha1 hb hb1
  simp only [sub_sub_cancel] at h0 h1
  unfold GouWeightedDecay.sumX
  rw [← h0, ← h1, GouParityRecovery.parity_numerator (1 - t) (1 - s) ha hb]
  rw [show (1 - t) + (1 - s) - 1 = -(s + t - 1) by ring,
    show (1 - t) - (1 - s) = s - t by ring]

lemma euler_reflected_eq (q : ℕ) (s t : ℂ) :
    GouReflectedKernel.kernel q s t =
      riemannZeta (1 - (s + t - 1)) * riemannZeta (1 + (s + t - 1)) * reflE q (s + t - 1) := by
  set z : ℂ := s + t - 1
  have h2st : 2 - s - t = 1 - z := by dsimp [z]; ring
  have hst : s + t = 1 + z := by dsimp [z]; ring
  unfold GouReflectedKernel.kernel GouMainAnalytic.Z reflE reflB reflA
  rw [h2st, hst, finiteEuler_one]
  have hfin :
      (GouReciprocalKernel.finiteEuler q (1 - z) * GouReciprocalKernel.finiteEuler q (1 + z)) /
        (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℂ))) ^ 2 =
      ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-1 + z)) * (1 - (p : ℂ) ^ (-1 - z)) /
        (1 - 1 / (p : ℂ)) ^ 2 := by
    unfold GouReciprocalKernel.finiteEuler
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [show -(1 - z) = -1 + z by ring, show -(1 + z) = -1 - z by ring]
  have hA :
      GouEulerStrip.A q (1 - t) (1 - s) s t =
        ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then
          1 - ((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1)) ^ 2 else 1 := by
    unfold GouEulerStrip.A GouEulerStrip.factor
    refine tprod_congr fun p => ?_
    split_ifs with hp
    · have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
      have hp1 : (p : ℂ) - 1 ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
        have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
        linarith
      have hpinv : 1 - (p : ℂ)⁻¹ ≠ 0 := by
        intro h
        have : ((p : ℂ) - 1) / (p : ℂ) = 0 := by
          have : 1 - (p : ℂ)⁻¹ = ((p : ℂ) - 1) / (p : ℂ) := by field_simp [hp0]
          rw [← this, h]
        exact hp1 ((div_eq_zero_iff.mp this).resolve_right hp0)
      have e1 : -s - t = -1 - z := by dsimp [z]; ring
      have e2 : -(1 - t) - t = (-1 : ℂ) := by ring
      have e3 : -(1 - s) - s = (-1 : ℂ) := by ring
      have hpz : (p : ℂ) ^ (-1 - z) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-z) := by
        rw [show (-1 - z : ℂ) = (-1 : ℂ) + (-z) by ring, Complex.cpow_add _ _ hp0,
          Complex.cpow_neg_one]
      rw [e1, e2, e3, Complex.cpow_neg_one, hpz]
      field_simp [hp0, hp1, hpinv]
      ring
    · rfl
  rw [hA]
  calc
    riemannZeta (1 - z) * GouReciprocalKernel.finiteEuler q (1 - z) *
        (riemannZeta (1 + z) * GouReciprocalKernel.finiteEuler q (1 + z)) *
        (∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then
          1 - ((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1)) ^ 2 else 1) /
        (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℂ))) ^ 2
        = riemannZeta (1 - z) * riemannZeta (1 + z) *
            ((GouReciprocalKernel.finiteEuler q (1 - z) * GouReciprocalKernel.finiteEuler q (1 + z)) /
              (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℂ))) ^ 2 *
              (∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then
                1 - ((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1)) ^ 2 else 1)) := by ring
    _ = _ := by rw [hfin]

lemma trig_prod_eq (s t : ℂ) :
    2 * Complex.cos ((Real.pi : ℂ) * (s - t) / 2) *
      Complex.cos ((Real.pi : ℂ) * (s + t - 1) / 2) =
    Complex.sin ((Real.pi : ℂ) * s) + Complex.sin ((Real.pi : ℂ) * t) := by
  let A : ℂ := (Real.pi : ℂ) * (s - t) / 2
  let B : ℂ := (Real.pi : ℂ) * (s + t - 1) / 2
  have h1 : Complex.cos (A + B) = Complex.sin ((Real.pi : ℂ) * s) := by
    have he : A + B = (Real.pi : ℂ) * s - (Real.pi : ℂ) / 2 := by dsimp [A, B]; ring
    rw [he, Complex.cos_sub, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  have h2 : Complex.cos (A - B) = Complex.sin ((Real.pi : ℂ) * t) := by
    have he : A - B = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * t := by dsimp [A, B]; ring
    rw [he, Complex.cos_sub, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  rw [← h1, ← h2, Complex.cos_add, Complex.cos_sub]
  ring

lemma deltaMain_eq_refl (q : ℕ) [NeZero q] {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (s t : ℂ) (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η) :
    WC s t * GouWeightedDecay.deltaMain q s t =
      ΔC q * (q : ℂ) ^ (-(s + t - 1)) * reflE q (s + t - 1) * reflG s t := by
  set z : ℂ := s + t - 1
  have hz0 : 0 < z.re := by dsimp [z]; simp [hs, ht]; linarith
  have hz1 : z.re < 1 := by dsimp [z]; simp [hs, ht]; linarith
  have hs0 : 0 < s.re := by linarith
  have hs1 : s.re < 1 := by linarith
  have ht0 : 0 < t.re := by linarith
  have ht1 : t.re < 1 := by linarith
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hz_ne : z ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hz_ne1 : z ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hzn : ∀ n : ℕ, z ≠ -(n : ℂ) := fun n h => by
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hst_ne : s + t ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp [hs, ht] at this; linarith
  have hGs : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have hGt : Complex.Gamma t ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ht0
  have hGz : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz0
  have hG1s : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hG1t : Complex.Gamma (1 - t) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hsins : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
    intro h
    have hr := Complex.Gamma_mul_Gamma_one_sub s
    rw [h, div_zero] at hr
    exact (mul_ne_zero hGs hG1s) hr
  have hsint : Complex.sin ((Real.pi : ℂ) * t) ≠ 0 := by
    intro h
    have hr := Complex.Gamma_mul_Gamma_one_sub t
    rw [h, div_zero] at hr
    exact (mul_ne_zero hGt hG1t) hr
  have href_s : Complex.Gamma (1 - s) = (Real.pi : ℂ) / (Complex.Gamma s * Complex.sin ((Real.pi : ℂ) * s)) := by
    have hr := Complex.Gamma_mul_Gamma_one_sub s
    field_simp [hGs, hsins] at hr ⊢
    linear_combination hr
  have href_t : Complex.Gamma (1 - t) = (Real.pi : ℂ) / (Complex.Gamma t * Complex.sin ((Real.pi : ℂ) * t)) := by
    have hr := Complex.Gamma_mul_Gamma_one_sub t
    field_simp [hGt, hsint] at hr ⊢
    linear_combination hr
  have hGstp1 : Complex.Gamma (s + t + 1) = (s + t) * z * Complex.Gamma z := by
    rw [show s + t + 1 = (s + t) + 1 by ring, Complex.Gamma_add_one (s + t) hst_ne,
      show s + t = z + 1 by dsimp [z]; ring, Complex.Gamma_add_one z hz_ne]
    ring
  have hzeta : riemannZeta (1 - z) =
      Complex.Gammaℂ z * Complex.cos ((Real.pi : ℂ) * z / 2) * riemannZeta z := by
    rw [riemannZeta_one_sub hzn hz_ne1, Complex.Gammaℂ_def]
  unfold GouWeightedDecay.deltaMain
  rw [← delta_eq_parity_sub q, sumX_eq q s t hs0 hs1 ht0 ht1, euler_reflected_eq q s t]
  change WC s t * (ΔC q / 2 *
    ((q : ℂ) ^ (-z) * Complex.Gammaℂ (1 - t) * Complex.Gammaℂ (1 - s) *
      Complex.cos ((Real.pi : ℂ) * (s - t) / 2)) *
    (riemannZeta (1 - z) * riemannZeta (1 + z) * reflE q z)) = _
  rw [hzeta]
  have htriple := GouArchimedeanKernel.gammaC_triple (1 - t) (1 - s) z (by dsimp [z]; ring)
  have htrig := trig_prod_eq s t
  change 2 * Complex.cos ((Real.pi : ℂ) * (s - t) / 2) * Complex.cos ((Real.pi : ℂ) * z / 2) =
    Complex.sin ((Real.pi : ℂ) * s) + Complex.sin ((Real.pi : ℂ) * t) at htrig
  unfold WC reflG
  change (Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) / Complex.Gamma (s + t + 1) *
      mellin wC (s + t + 1)) * _ =
    ΔC q * (q : ℂ) ^ (-z) * reflE q z *
      ((Real.pi : ℂ) *
        (Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) /
          (Complex.Gamma s * Complex.Gamma t * (s + t))) *
        (riemannZeta z * riemannZeta (1 + z) / z) *
        ((Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹) *
        mellin wC (s + t + 1))
  rw [hGstp1]
  have hcore :
      (Complex.Gammaℂ (1 - t) * Complex.Gammaℂ (1 - s) * Complex.Gammaℂ z) *
        (Complex.cos ((Real.pi : ℂ) * (s - t) / 2) * Complex.cos ((Real.pi : ℂ) * z / 2)) / 2 =
      (Real.pi : ℂ) * Complex.Gamma z / (Complex.Gamma s * Complex.Gamma t) *
        ((Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹) := by
    rw [htriple, href_s, href_t]
    have hcos : Complex.cos ((Real.pi : ℂ) * (s - t) / 2) * Complex.cos ((Real.pi : ℂ) * z / 2) =
        (Complex.sin ((Real.pi : ℂ) * s) + Complex.sin ((Real.pi : ℂ) * t)) / 2 := by
      linear_combination htrig / 2
    rw [hcos]
    field_simp [hπ, hGs, hGt, hsins, hsint]
    ring
  calc
    (Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) / ((s + t) * z * Complex.Gamma z) *
        mellin wC (s + t + 1)) *
      (ΔC q / 2 *
        ((q : ℂ) ^ (-z) * Complex.Gammaℂ (1 - t) * Complex.Gammaℂ (1 - s) *
          Complex.cos ((Real.pi : ℂ) * (s - t) / 2)) *
        (Complex.Gammaℂ z * Complex.cos ((Real.pi : ℂ) * z / 2) * riemannZeta z *
          riemannZeta (1 + z) * reflE q z))
        = (Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) / ((s + t) * z * Complex.Gamma z) *
            mellin wC (s + t + 1)) *
          (ΔC q * (q : ℂ) ^ (-z) * reflE q z * riemannZeta z * riemannZeta (1 + z)) *
          ((Complex.Gammaℂ (1 - t) * Complex.Gammaℂ (1 - s) * Complex.Gammaℂ z) *
            (Complex.cos ((Real.pi : ℂ) * (s - t) / 2) * Complex.cos ((Real.pi : ℂ) * z / 2)) / 2) := by
          ring
    _ = (Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) / ((s + t) * z * Complex.Gamma z) *
            mellin wC (s + t + 1)) *
          (ΔC q * (q : ℂ) ^ (-z) * reflE q z * riemannZeta z * riemannZeta (1 + z)) *
          ((Real.pi : ℂ) * Complex.Gamma z / (Complex.Gamma s * Complex.Gamma t) *
            ((Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹)) := by
          rw [hcore]
    _ = _ := by
          field_simp [hGs, hGt, hGz, hst_ne, hz_ne]

lemma sum_deltaMain_eq_reflF (N : ℕ) (hN : 0 < N) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (p : ℝ × ℝ) :
    (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
      if hq : q = 0 then (0 : ℂ) else
        letI : NeZero q := ⟨hq⟩
        (N : ℂ) ^ (lineC η p.1 + lineC η p.2) *
          WC (lineC η p.1) (lineC η p.2) * GouWeightedDecay.deltaMain q (lineC η p.1) (lineC η p.2)) =
    (N : ℂ) * reflF N (2 * η) p := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set s : ℂ := lineC η p.1
  set t : ℂ := lineC η p.2
  set z : ℂ := s + t - 1
  have hpow : (N : ℂ) ^ (s + t) = (N : ℂ) * (N : ℂ) ^ z := by
    rw [show s + t = 1 + z by dsimp [z]; ring, Complex.cpow_add _ _ hN0, Complex.cpow_one]
  unfold reflF reflS
  rw [← lineC_eq_half η p.1, ← lineC_eq_half η p.2]
  change _ = (N : ℂ) * ((N : ℂ) ^ z *
    (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), ΔC q * (q : ℂ) ^ (-z) * reflE q z) * reflG s t)
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
  have hq0 : q ≠ 0 := by omega
  letI : NeZero q := ⟨hq0⟩
  rw [dif_neg hq0, mul_assoc, deltaMain_eq_refl q hη hη1 s t (lineC_re η p.1) (lineC_re η p.2), hpow]
  ring


lemma sum_deltaMain_eq_refl_subset (N : ℕ) (hN : 0 < N) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (S : Finset ℕ) (hS : ∀ q ∈ S, 3 ≤ q) (p : ℝ × ℝ) :
    (∑ q ∈ S,
      if hq : q = 0 then (0 : ℂ) else
        letI : NeZero q := ⟨hq⟩
        (N : ℂ) ^ (lineC η p.1 + lineC η p.2) *
          WC (lineC η p.1) (lineC η p.2) * GouWeightedDecay.deltaMain q (lineC η p.1) (lineC η p.2)) =
    (N : ℂ) * ((N : ℂ) ^ (lineC η p.1 + lineC η p.2 - 1) *
      (∑ q ∈ S, ΔC q * (q : ℂ) ^ (-(lineC η p.1 + lineC η p.2 - 1)) *
        reflE q (lineC η p.1 + lineC η p.2 - 1)) *
      reflG (lineC η p.1) (lineC η p.2)) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set s : ℂ := lineC η p.1
  set t : ℂ := lineC η p.2
  set z : ℂ := s + t - 1
  have hpow : (N : ℂ) ^ (s + t) = (N : ℂ) * (N : ℂ) ^ z := by
    rw [show s + t = 1 + z by dsimp [z]; ring, Complex.cpow_add _ _ hN0, Complex.cpow_one]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq3 : 3 ≤ q := hS q hq
  have hq0 : q ≠ 0 := by omega
  letI : NeZero q := ⟨hq0⟩
  rw [dif_neg hq0, mul_assoc, deltaMain_eq_refl q hη hη1 s t (lineC_re η p.1) (lineC_re η p.2), hpow]
  ring

/-! ### Section 6: Integrability helpers and Bridge 4 (Main Barnes reduction) -/

lemma integrable_pow_mul {N : ℕ} (hN : 0 < N) {η : ℝ} {f : ℝ × ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun p : ℝ × ℝ => (N : ℂ) ^ (lineC η p.1 + lineC η p.2) * f p) := by
  have hNR0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcont : Continuous (fun p : ℝ × ℝ => (N : ℂ) ^ (lineC η p.1 + lineC η p.2)) := by
    refine Continuous.cpow continuous_const ?_ (fun _ => Or.inl hNR0)
    unfold lineC; fun_prop
  refine (hf.norm.const_mul ((N : ℝ) ^ (1 + 2 * η))).mono'
    (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
  rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNR0]
  have hre : (lineC η p.1 + lineC η p.2).re = 1 + 2 * η := by
    simp [lineC_re]; ring
  rw [hre]

lemma integrable_reflected_combo (q : ℕ) (hq : 3 ≤ q) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (m₀ m₁ : ℂ) :
    Integrable (fun p : ℝ × ℝ =>
      let s := lineC η p.1
      let t := lineC η p.2
      WC s t * (m₀ * GouMainAnalytic.X q 0 s * GouMainAnalytic.X q 0 t +
        m₁ * GouMainAnalytic.X q 1 s * GouMainAnalytic.X q 1 t) *
        GouReflectedKernel.kernel q s t) := by
  have href := (Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinReflectedTail
    q hq η 0 hη hη1 le_rfl m₀ m₁).1
  refine href.congr (Eventually.of_forall fun p => ?_)
  change WC (lineC η p.1) (lineC η p.2) *
      (m₀ * GouMainAnalytic.X q 0 (lineC η p.1) * GouMainAnalytic.X q 0 (lineC η p.2) +
        m₁ * GouMainAnalytic.X q 1 (lineC η p.1) * GouMainAnalytic.X q 1 (lineC η p.2)) *
      (GouMainAnalytic.Z q (2 - lineC η p.1 - lineC η p.2) *
        GouMainAnalytic.Z q (lineC η p.1 + lineC η p.2) *
        GouEulerStrip.A q (1 - lineC η p.2) (1 - lineC η p.1) (lineC η p.1) (lineC η p.2) /
        (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℂ))) ^ 2) = _
  rw [K_eq_kernel]

lemma integrable_direct_q (q : ℕ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    Integrable (fun p : ℝ × ℝ =>
      WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)) := by
  let C : ℝ := 16 * (Real.exp 20 * (20 : ℝ) ^ (-2 - 2 * η)) / η ^ 3
  have hdom : Integrable (fun p : ℝ × ℝ => C * BLogTail.product (5 / 4) 1 p) :=
    (BLogTail.product_integrable (by norm_num) (by norm_num)).const_mul C
  have hmeas_W : Continuous (fun p : ℝ × ℝ => WC (lineC η p.1) (lineC η p.2)) := by
    have h1 : Continuous (fun p : ℝ × ℝ => lineC η p.1) := by unfold lineC; fun_prop
    have h2 : Continuous (fun p : ℝ × ℝ => lineC η p.2) := by unfold lineC; fun_prop
    have hM : Continuous (fun p : ℝ × ℝ => mellin wC (lineC η p.1 + lineC η p.2 + 1)) := by
      have hw_eq : wC = GouSelectorTransform.weight := by
        funext x
        unfold wC wR sincR GouSelectorTransform.weight GouExactSelector.select
        by_cases hx : x = 1
        · simp [hx]
        · rw [if_neg hx, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx))]
      rw [hw_eq]
      refine continuous_iff_continuousAt.mpr fun p => ?_
      have hre : 0 < (lineC η p.1 + lineC η p.2 + 1).re := by simp [lineC_re]; linarith
      have hsum : Continuous (fun p : ℝ × ℝ => lineC η p.1 + lineC η p.2 + 1) :=
        (h1.add h2).add continuous_const
      exact ContinuousAt.comp (g := mellin GouSelectorTransform.weight)
        (f := fun p : ℝ × ℝ => lineC η p.1 + lineC η p.2 + 1)
        (GouSelectorTransform.weight_mellin_diff hre).continuousAt hsum.continuousAt
    have hG1 : Continuous (fun p : ℝ × ℝ => Complex.Gamma (lineC η p.1 + 1 / 2)) :=
      continuous_iff_continuousAt.mpr fun p =>
        (GouGammaUniform.gamma_continuousAt (by simp [lineC_re]; linarith)).comp
          (h1.add continuous_const).continuousAt
    have hG2 : Continuous (fun p : ℝ × ℝ => Complex.Gamma (lineC η p.2 + 1 / 2)) :=
      continuous_iff_continuousAt.mpr fun p =>
        (GouGammaUniform.gamma_continuousAt (by simp [lineC_re]; linarith)).comp
          (h2.add continuous_const).continuousAt
    have hG3 : Continuous (fun p : ℝ × ℝ => Complex.Gamma (lineC η p.1 + lineC η p.2 + 1)) :=
      continuous_iff_continuousAt.mpr fun p =>
        (GouGammaUniform.gamma_continuousAt (by simp [lineC_re]; linarith)).comp
          ((h1.add h2).add continuous_const).continuousAt
    unfold WC
    refine ((hG1.mul hG2).div hG3 fun p =>
      Complex.Gamma_ne_zero_of_re_pos (by simp [lineC_re]; linarith)).mul hM
  have hmeas_P : Continuous (fun p : ℝ × ℝ => PC q (lineC η p.1 + lineC η p.2)) := by
    let u : ℕ → ℝ := fun n => if n ≤ 1 then 0 else (2 / η ^ 2) * (n : ℝ) ^ (-1 - η)
    have hu_sum : Summable u := by
      have hbase : Summable (fun n : ℕ => (2 / η ^ 2) * (n : ℝ) ^ (-1 - η)) :=
        (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
      refine hbase.of_nonneg_of_le (fun n => by dsimp [u]; split_ifs <;> positivity) (fun n => ?_)
      dsimp [u]; split_ifs
      · positivity
      · exact le_rfl
    unfold PC
    refine continuous_tsum (f := fun (n : ℕ) (p : ℝ × ℝ) =>
      if n.Coprime q then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 /
        (n : ℂ) ^ (lineC η p.1 + lineC η p.2) else 0) (fun n => ?_) hu_sum (fun n p => ?_)
    · by_cases hcop : n.Coprime q
      · have hite : (fun p : ℝ × ℝ => if n.Coprime q then
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 / (n : ℂ) ^ (lineC η p.1 + lineC η p.2) else 0) =
            (fun p : ℝ × ℝ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 / (n : ℂ) ^ (lineC η p.1 + lineC η p.2)) := by
          funext p; exact ite_eq_left_iff.mpr (fun h => absurd hcop h)
        rw [hite]
        by_cases hn0 : n = 0
        · subst hn0; simp [ArithmeticFunction.map_zero]; exact continuous_const
        · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hcp : Continuous (fun p : ℝ × ℝ => (n : ℂ) ^ (lineC η p.1 + lineC η p.2)) := by
            refine Continuous.cpow continuous_const ?_ (fun _ => Or.inl hnpos)
            unfold lineC; fun_prop
          exact continuous_const.div hcp fun p =>
            Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hn0))
      · have hite : (fun p : ℝ × ℝ => if n.Coprime q then
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 / (n : ℂ) ^ (lineC η p.1 + lineC η p.2) else 0) =
            (fun _ : ℝ × ℝ => (0 : ℂ)) := by
          funext p; exact ite_eq_right_iff.mpr (fun h => absurd h hcop)
        rw [hite]; exact continuous_const
    · dsimp only [u]
      by_cases hn1 : n ≤ 1
      · rw [if_pos hn1]
        have hΛ0 : ArithmeticFunction.vonMangoldt n = 0 := by
          have : n = 0 ∨ n = 1 := by omega
          rcases this with rfl | rfl <;> simp
        simp [hΛ0]
      · rw [if_neg hn1]
        split_ifs
        · have hn2 : 1 ≤ n := by omega
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          have hzre : (lineC η p.1 + lineC η p.2).re = 1 + 2 * η := by simp [lineC_re]; ring
          have hnrm : ‖(n : ℂ) ^ (lineC η p.1 + lineC η p.2)‖ = (n : ℝ) ^ (1 + 2 * η) := by
            simpa [Complex.ofReal_natCast, hzre] using
              Complex.norm_cpow_eq_rpow_re_of_pos hnpos (lineC η p.1 + lineC η p.2)
          rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, hnrm]
          have hlog : (Real.log (n : ℝ)) ^ 2 ≤ 2 * (n : ℝ) ^ η / η ^ 2 := by
            have hb := Real.pow_div_factorial_le_exp (η * Real.log (n : ℝ))
              (mul_nonneg hη.le (Real.log_nonneg hn1R)) 2
            norm_num [Nat.factorial] at hb
            rw [Real.rpow_def_of_pos hnpos, mul_comm (Real.log (n : ℝ)) η,
              le_div_iff₀ (by positivity)]
            nlinarith only [hb]
          have hsq := (pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg
            ArithmeticFunction.vonMangoldt_le_log 2).trans hlog
          calc
            (ArithmeticFunction.vonMangoldt n) ^ 2 / (n : ℝ) ^ (1 + 2 * η)
                ≤ (2 * (n : ℝ) ^ η / η ^ 2) / (n : ℝ) ^ (1 + 2 * η) := by gcongr
            _ = (2 / η ^ 2) * ((n : ℝ) ^ η / (n : ℝ) ^ (1 + 2 * η)) := by ring
            _ = _ := by rw [← Real.rpow_sub hnpos]; congr 2; ring
        · rw [norm_zero]; positivity
  refine hdom.mono' ((hmeas_W.mul continuous_const).mul hmeas_P).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have hW := Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEnvelope (lineC η p.1) (lineC η p.2)
    (by rw [lineC_re]; linarith) (by rw [lineC_re]; linarith)
    (by rw [lineC_re]; linarith) (by rw [lineC_re]; linarith)
  change ‖WC (lineC η p.1) (lineC η p.2)‖ ≤ _ at hW
  have hre : -((lineC η p.1 + lineC η p.2).re + 1) = -2 - 2 * η := by simp [lineC_re]; ring
  rw [hre, Complex.add_im, lineC_im, lineC_im] at hW
  have hsq (x : ℝ) : Real.sqrt (1 + |x| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |x|) ≤
      2 * BLogTail.poly 1 |x| := by
    have h1 : Real.sqrt (1 + |x| ^ 2) ≤ 1 + |x| := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [abs_nonneg x]
    have h2 : Real.sqrt (1 + 2 * Real.pi * |x|) ≤ 1 + 4 * |x| := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (abs_nonneg x), sq_nonneg |x|]
    have h3 : (1 + |x|) * (1 + 4 * |x|) ≤ 2 * BLogTail.poly 1 |x| := by
      unfold BLogTail.poly; nlinarith [abs_nonneg x]
    exact (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)).trans h3
  have hexp : Real.exp (-(Real.pi / 2) * (|p.1| + |p.2|) +
      Real.arctan (Real.pi / 10) * |p.1 + p.2|) ≤
      Real.exp (-(5 / 4 : ℝ) * |p.1|) * Real.exp (-(5 / 4 : ℝ) * |p.2|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have ha : 0 ≤ Real.arctan (Real.pi / 10) := Real.arctan_nonneg.mpr (by positivity)
    have hθ := Real.arctan_le_self (show 0 ≤ Real.pi / 10 by positivity)
    have hd : (5 / 4 : ℝ) ≤ Real.pi / 2 - Real.arctan (Real.pi / 10) := by
      linarith [Real.pi_gt_d2]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr (abs_add_le p.1 p.2)),
      mul_nonneg (sub_nonneg.mpr hd) (add_nonneg (abs_nonneg p.1) (abs_nonneg p.2))]
  have hW_le : ‖WC (lineC η p.1) (lineC η p.2)‖ ≤
      (Real.exp 20 * (20 : ℝ) ^ (-2 - 2 * η)) *
        (2 * BLogTail.poly 1 |p.1|) * (2 * BLogTail.poly 1 |p.2|) *
        (Real.exp (-(5 / 4 : ℝ) * |p.1|) * Real.exp (-(5 / 4 : ℝ) * |p.2|)) := by
    have hamp : 0 < Real.exp 20 * (20 : ℝ) ^ (-2 - 2 * η) := by positivity
    refine hW.trans ?_
    have hP1 := BLogTail.poly_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (abs_nonneg p.1)
    have hP2 := BLogTail.poly_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (abs_nonneg p.2)
    have hstep1 := mul_le_mul_of_nonneg_left (hsq p.1) hamp.le
    have hstep2 := mul_le_mul hstep1 (hsq p.2) (by positivity) (by positivity)
    exact mul_le_mul hstep2 hexp (Real.exp_pos _).le (by positivity)
  have hδ : ‖ΔC q‖ ≤ 2 := SqrtDirectExterior.delta_bound q
  have hP : ‖PC q (lineC η p.1 + lineC η p.2)‖ ≤ 2 / η ^ 3 :=
    SqrtDirectExterior.series_bound hη q (by simp [lineC_re]; ring)
  rw [norm_mul, norm_mul]
  calc
    ‖WC (lineC η p.1) (lineC η p.2)‖ * ‖ΔC q‖ * ‖PC q (lineC η p.1 + lineC η p.2)‖
        ≤ ((Real.exp 20 * (20 : ℝ) ^ (-2 - 2 * η)) *
            (2 * BLogTail.poly 1 |p.1|) * (2 * BLogTail.poly 1 |p.2|) *
            (Real.exp (-(5 / 4 : ℝ) * |p.1|) * Real.exp (-(5 / 4 : ℝ) * |p.2|))) *
            2 * (2 / η ^ 3) := by
          have hP1 := BLogTail.poly_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (abs_nonneg p.1)
          have hP2 := BLogTail.poly_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (abs_nonneg p.2)
          exact mul_le_mul (mul_le_mul hW_le hδ (norm_nonneg _) (by positivity))
            hP (norm_nonneg _) (by positivity)
    _ = C * BLogTail.product (5 / 4) 1 p := by
          dsimp [C, BLogTail.product, BLogTail.profile]
          ring

lemma main_term_barnes_reduction (N q : ℕ) [NeZero q] (hN : 2 ≤ N) (hq : 3 ≤ q)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    let fMain := fun p : ℝ × ℝ =>
      let s := lineC η p.1
      let t := lineC η p.2
      (N : ℂ) ^ (s + t) * WC s t * ((GouConductorProjection.count q : ℂ) * GouBarnesKernel.core q s t)
    Integrable fMain ∧
    Integrable (fun y : ℝ =>
      (GouConductorProjection.count q : ℂ) *
        ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        ((Real.pi / 8 : ℝ) : ℂ) *
        mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) ∧
    (∫ p : ℝ × ℝ, fMain p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) =
      (N : ℂ) * ((∫ y : ℝ,
        (GouConductorProjection.count q : ℂ) * ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          ((Real.pi / 8 : ℝ) : ℂ) * mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) /
        ((2 * Real.pi : ℝ) : ℂ)) := by
  intro fMain
  have hNpos : 0 < N := by omega
  have hNR0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hN0C : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hint : Integrable fMain := by
    have hbase := integrable_reflected_combo q hq hη hη1
      ((GouConductorProjection.count q : ℂ) / 2) (-((GouConductorProjection.count q : ℂ) / 2))
    refine (integrable_pow_mul (η := η) hNpos hbase).congr (Eventually.of_forall fun p => ?_)
    dsimp only [fMain, GouBarnesKernel.core]
    ring
  have hshear_int : Integrable (fun p : ℝ × ℝ => fMain (GouBarnesAssembly.shear p)) :=
    GouBarnesAssembly.shear_preserving.integrable_comp_of_integrable hint
  have hinner (y : ℝ) :
      (∫ u : ℝ, fMain (GouBarnesAssembly.shear (y, u))) / ((2 * Real.pi : ℝ) : ℂ) =
        (N : ℂ) *
          ((GouConductorProjection.count q : ℂ) *
            ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
            GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
            ((Real.pi / 8 : ℝ) : ℂ) *
            mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) := by
    let z : ℂ := ((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hzre : z.re = 2 * η := by simp [z]
    have hbarnes := (Conjectures.Goldbach.AlpogeRouteRatiosSqrtMainBarnesConvolution
      z (by rw [hzre]; linarith) (by rw [hzre]; linarith)).2
    have hσ : (1 + z.re) / 2 = 1 / 2 + η := by rw [hzre]; ring
    have hpoint (u : ℝ) :
        fMain (GouBarnesAssembly.shear (y, u)) =
          ((N : ℂ) * ((GouConductorProjection.count q : ℂ) * ((N : ℂ) / (q : ℂ)) ^ z *
            GouEulerKernel.D q z * mellin wC (z + 2))) *
          (Complex.Gamma ((((1 + z.re) / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I + 1 / 2) *
            Complex.Gamma (1 + z - ((((1 + z.re) / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) + 1 / 2) *
            Complex.Gamma (1 - ((((1 + z.re) / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
            Complex.Gamma (1 - (1 + z - ((((1 + z.re) / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I))) /
            (Complex.Gamma (z + 2) * Complex.Gamma (1 - z))) := by
      have hsh : GouBarnesAssembly.shear (y, u) = (u, -u + y) := rfl
      rw [hsh]
      dsimp only [fMain]
      set s : ℂ := lineC η u
      set t : ℂ := lineC η (-u + y)
      have hs_eq : s = (((1 + z.re) / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I := by
        dsimp [s, lineC]; rw [hσ]
      have ht_eq : t = 1 + z - s := by
        dsimp [s, t, lineC, z]; push_cast; ring
      have hst_eq : s + t = 1 + z := by rw [ht_eq]; ring
      have hcore := GouBarnesKernel.core_eq q hη hη1 s t (lineC_re η u) (lineC_re η (-u + y))
      have hdiv : ((N : ℂ) / (q : ℂ)) ^ z = (N : ℂ) ^ z * (q : ℂ) ^ (-z) := by
        rw [← Complex.ofReal_natCast N, ← Complex.ofReal_natCast q,
          Complex.div_cpow_ofReal_nonneg hNR0.le hq0.le, Complex.cpow_neg, div_eq_mul_inv]
      rw [hcore, show s + t - 1 = z by rw [hst_eq]; ring, hst_eq,
        Complex.cpow_add _ _ hN0C, Complex.cpow_one, hdiv]
      unfold WC
      rw [hst_eq, show 1 + z + 1 = z + 2 by ring, ← hs_eq, ← ht_eq]
      ring
    simp_rw [hpoint]
    rw [integral_const_mul, mul_div_assoc, hbarnes]
    ring
  have hy_int : Integrable (fun y : ℝ =>
      (GouConductorProjection.count q : ℂ) *
        ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        ((Real.pi / 8 : ℝ) : ℂ) *
        mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) := by
    have h1 := ((hshear_int.integral_prod_left).div_const ((2 * Real.pi : ℝ) : ℂ)).const_mul ((N : ℂ)⁻¹)
    refine h1.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hinner y, inv_mul_cancel_left₀ hN0C]
  refine ⟨hint, hy_int, ?_⟩
  have hshear_eq := GouBarnesAssembly.shear_preserving.integral_comp
    GouBarnesAssembly.shear.measurableEmbedding fMain
  rw [← hshear_eq]
  change (∫ p : ℝ × ℝ, fMain (GouBarnesAssembly.shear p) ∂(volume.prod volume)) /
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ) = _
  rw [MeasureTheory.integral_prod _ hshear_int]
  have hsq : (((2 * Real.pi) ^ 2 : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsq, ← div_div, ← integral_div]
  simp_rw [hinner]
  rw [integral_const_mul, mul_div_assoc]

end
end Cond25Assembly
