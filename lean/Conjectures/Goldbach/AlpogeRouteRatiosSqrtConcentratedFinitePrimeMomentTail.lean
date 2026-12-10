import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedOneVariableZeroInversion
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredZeroWindow

import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedMomentVonMangoldt
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedParityPropagatedWindowError.Shell

open Complex Filter MeasureTheory
open scoped Topology

namespace ConcFullWindowLimit

private noncomputable def point (u y : ℝ) : ℂ := ((1 / 2 + u : ℝ) : ℂ) + (y : ℂ) * Complex.I

private noncomputable def G (z : ℂ) : ℂ := deriv Complex.Gamma z / Complex.Gamma z

private lemma point_re (u y : ℝ) : (point u y).re = 1 / 2 + u := by
  simp [point, Complex.mul_re]

private lemma point_im (u y : ℝ) : (point u y).im = y := by
  simp [point, Complex.mul_im]

/- The scalar estimates below are from kaiserunix’s published EnergyToPrimes proof,
   revision 7ad7f2f6c. The same bounds apply to each cutoff in the limit. -/
private lemma term_bound {η y γ : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 16) (m : ℕ) :
    ‖(m : ℂ) * ((point η y - point 0 γ)⁻¹ - (point (5 / 2) y - point 0 γ)⁻¹)‖ ≤
      ((5 / 2 : ℝ) / η) * ((m : ℝ) * (5 / 2) / ((5 / 2) ^ 2 + (y - γ) ^ 2)) := by
  let a := point η y - point 0 γ
  let b := point (5 / 2) y - point 0 γ
  have hsq (v : ℝ) : ‖point v y - point 0 γ‖ ^ 2 = v ^ 2 + (y - γ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, point_re, point_im, add_zero]
    ring
  have ha : ‖a‖ ^ 2 = η ^ 2 + (y - γ) ^ 2 := hsq η
  have hb : ‖b‖ ^ 2 = (5 / 2) ^ 2 + (y - γ) ^ 2 := hsq (5 / 2)
  have hposA : 0 < ‖a‖ := by
    by_contra! h
    have hz := le_antisymm h (norm_nonneg a)
    rw [hz] at ha
    nlinarith only [ha, sq_pos_of_pos hη, sq_nonneg (y - γ)]
  have hposB : 0 < ‖b‖ := by
    by_contra! h
    have hz := le_antisymm h (norm_nonneg b)
    rw [hz] at hb
    nlinarith only [hb, sq_nonneg (y - γ)]
  have hcmp : η * ‖b‖ ≤ (5 / 2) * ‖a‖ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    rw [mul_pow, mul_pow, ha, hb]
    have hηsq : η ^ 2 ≤ (5 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hη.le (by linarith) 2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hηsq) (sq_nonneg (y - γ))]
  have hden : (η / (5 / 2)) * ((5 / 2) ^ 2 + (y - γ) ^ 2) ≤ ‖a‖ * ‖b‖ := by
    have hs : (η / (5 / 2)) * ‖b‖ ≤ ‖a‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 5 / 2)]
      simpa only [mul_comm] using hcmp
    rw [← hb]
    simpa only [sq, mul_assoc] using mul_le_mul_of_nonneg_right hs (norm_nonneg b)
  have hab : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by
    field_simp [norm_pos_iff.mp hposA, norm_pos_iff.mp hposB]
  have hba : b - a = ((5 / 2 - η : ℝ) : ℂ) := by
    dsimp [a, b, point]
    push_cast
    ring
  change ‖(m : ℂ) * (a⁻¹ - b⁻¹)‖ ≤ _
  rw [norm_mul, Complex.norm_natCast, hab, norm_div, hba, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 5 / 2 - η), norm_mul]
  calc
    _ ≤ (m : ℝ) * ((5 / 2) / (‖a‖ * ‖b‖)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by positivity))
        (Nat.cast_nonneg m)
    _ ≤ (m : ℝ) * ((5 / 2) / ((η / (5 / 2)) * ((5 / 2) ^ 2 + (y - γ) ^ 2))) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
        (Nat.cast_nonneg m)
    _ = _ := by
      have hR : 0 < (5 / 2 : ℝ) ^ 2 + (y - γ) ^ 2 := by positivity
      field_simp [hη.ne', hR.ne']

private lemma gamma_correction (η y : ℝ) (a : ℂ) (ha : a = 0 ∨ a = 1)
    (hη : 0 < η) (hη' : η ≤ 1 / 16) :
    ‖(G ((point (5 / 2) y + a) / 2) - G ((point η y + a) / 2)) / 2‖ ≤ 5 := by
  let zA := (point (5 / 2) y + a) / 2
  let zB := (point η y + a) / 2
  have haR : 0 ≤ a.re := by rcases ha with h | h <;> simp [h]
  have hA : 1 ≤ zA.re := by
    simp only [zA, Complex.div_ofNat_re, Complex.add_re, point_re]
    linarith
  have hB : 1 / 4 ≤ zB.re := by
    simp only [zB, Complex.div_ofNat_re, Complex.add_re, point_re]
    linarith
  have hsA : 1 ≤ (zA + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hsB : 1 ≤ (zB + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hz : zA + 1 - (zB + 1) = (((5 / 2 - η) / 2 : ℝ) : ℂ) := by
    dsimp only [zA, zB, point]
    push_cast
    ring
  have hnorm : ‖zA + 1 - (zB + 1)‖ ≤ 5 / 4 := by
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hs := Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds.BacklundGammaPhase.norm_digamma_sub_le_of_re_ge
    (N := 1) le_rfl hsA hsB
  have hshift : ‖Complex.digamma (zA + 1) - Complex.digamma (zB + 1)‖ ≤ 5 / 2 := by
    linarith only [hs, hnorm]
  have hne (z : ℂ) (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
    intro he
    rw [he, Complex.neg_re, Complex.natCast_re] at hz
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hinv (z : ℂ) {b : ℝ} (hb : 0 < b) (hz : b ≤ z.re) : ‖z⁻¹‖ ≤ b⁻¹ := by
    have hn := hz.trans (Complex.re_le_norm z)
    rw [norm_inv]
    exact (inv_le_inv₀ (hb.trans_le hn) hb).2 hn
  have hiA : ‖zA⁻¹‖ ≤ 1 := by
    simpa only [inv_one] using hinv zA zero_lt_one hA
  have hiB : ‖zB⁻¹‖ ≤ 4 := by
    simpa only [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] using
      hinv zB (by norm_num : 0 < (1 / 4 : ℝ)) hB
  have he : Complex.digamma zA - Complex.digamma zB =
      (Complex.digamma (zA + 1) - Complex.digamma (zB + 1)) + zB⁻¹ - zA⁻¹ := by
    rw [Complex.digamma_apply_add_one _ (hne zA (by linarith)),
      Complex.digamma_apply_add_one _ (hne zB (by linarith))]
    ring
  change ‖(Complex.digamma zA - Complex.digamma zB) / 2‖ ≤ _
  rw [he, norm_div, Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith only [hshift, hiA, hiB]

end ConcFullWindowLimit

set_option maxHeartbeats 4000000 in
private theorem full_window_limit : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let point := fun (u y : ℝ) => ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let G := fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z
    let P := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
      if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1
    let M := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
      (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) =>
      deriv χ.LFunction z / χ.LFunction z
    let K := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) =>
      (M q χ γ : ℂ)*((point u y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)
    let m := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R γ : ℝ) =>
      if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R then M q χ γ else 0
    let Z := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R u : ℝ) =>
      ∑' γ : ℝ, (m q χ R γ : ℂ)*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
    let B := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η u : ℝ) =>
      let a : ℝ := (P q χ).re
      let e := Real.exp (-η*u)-Real.exp (-(5/2)*u)
      let b := (Real.exp (-(1/2+a+η)*u)-Real.exp (-(3+a)*u))/(1-Real.exp (-2*u))
      (e : ℂ)*Z q χ R u+(b : ℂ)
    let T := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η y : ℝ) =>
      let a := P q χ
      let s := point η y
      let S := point (5/2) y
      (G ((S+a)/2)-G ((s+a)/2))/2 +
        ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R
          then K q χ η y γ else 0
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((x^64*Real.exp (84*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let J := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        B q χ R η u *
          ((x^(1+η+(j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))
    let K := fun (N j : ℕ) (η θ y : ℝ) =>
      ∫ u : ℝ,
        let x := Real.exp u/(N : ℝ)
        let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
        ((x^(1+η+(j : ℝ)) : ℝ) : ℂ)*Complex.exp (-rate*(x : ℂ))*
          Complex.exp (((y*u : ℝ) : ℂ)*Complex.I)
    let actual := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η y : ℝ) =>
      D q χ (point η y)-D q χ (point (5/2) y)
    GRH → ∀ (q N j : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (η θ : ℝ), 0 < η → η ≤ 1/16 →
        MeasureTheory.Integrable (fun y : ℝ => actual q χ η y*K N j η θ y) ∧
        Filter.Tendsto (fun R : ℝ => J q N χ j R η θ) Filter.atTop
          (nhds ((∫ y : ℝ, actual q χ η y*K N j η θ y)/(2*(Real.pi : ℂ))))) := by
  classical
  intro GRH pt G P M D A m Z B T sinc w W J K actual hGRH q N j _ hq hN χ hp η θ hη hη'
  let a := P q χ
  let correction (y : ℝ) := (G ((pt (5 / 2) y + a) / 2) - G ((pt η y + a) / 2)) / 2
  let term (y γ : ℝ) := A q χ η y γ
  let window (R γ : ℝ) : Prop := χ.completedLFunction (pt 0 γ) = 0 ∧ |γ| ≤ R
  let cut (R y γ : ℝ) : ℂ := if window R γ then term y γ else 0
  have hT (R y : ℝ) : T q χ R η y = correction y + ∑' γ, cut R y γ := rfl
  have hH (y : ℝ) := Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
    hGRH q hq χ hp η y hη
  have habs (y : ℝ) : Summable (fun γ => ‖term y γ‖) := (hH y).1
  have hactual (y : ℝ) : actual q χ η y = correction y + ∑' γ, term y γ := by
    rw [add_comm]
    exact (hH y).2.1
  have hzero (y γ : ℝ) (hγ : χ.completedLFunction (pt 0 γ) ≠ 0) : term y γ = 0 := by
    have hm : M q χ γ = 0 := by
      change (analyticOrderAt χ.completedLFunction (pt 0 γ)).toNat = 0
      simp only [analyticOrderAt_eq_zero.mpr (.inr hγ), ENat.toNat_zero]
    change (M q χ γ : ℂ) * _ = 0
    rw [hm, Nat.cast_zero, zero_mul]
  have hcut (R y γ : ℝ) : ‖cut R y γ‖ ≤ ‖term y γ‖ := by
    unfold cut
    split_ifs <;> simp only [le_refl, norm_zero, norm_nonneg]
  have hpointwise (y : ℝ) : Tendsto (fun R => T q χ R η y) atTop (𝓝 (actual q χ η y)) := by
    have htsum : Tendsto (fun R => ∑' γ, cut R y γ) atTop (𝓝 (∑' γ, term y γ)) :=
      tendsto_tsum_of_dominated_convergence (habs y)
        (fun γ => by
          apply tendsto_const_nhds.congr'
          filter_upwards [eventually_ge_atTop |γ|] with R hγR
          by_cases hγ : χ.completedLFunction (pt 0 γ) = 0
          · simp only [cut, window, hγ, hγR, and_self, ite_true]
          · simp only [cut, window, hγ, false_and, ite_false, hzero y γ hγ])
        (Eventually.of_forall fun R => hcut R y)
    rw [hactual]
    have hconst : Tendsto (fun _ : ℝ => correction y) atTop (𝓝 (correction y)) := tendsto_const_nhds
    simpa only [hT] using hconst.add htsum
  let c : ℝ := (5 / 2) / η
  let b : ℝ := 21 / 4 + |Real.log ((q : ℝ) / Real.pi)| / 2
  let C : ℝ := 5 + c * (b + 1 / 2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have ha : a = 0 ∨ a = 1 := by dsimp only [a, P]; split <;> simp
  have henv (R y : ℝ) : ‖T q χ R η y‖ ≤ C * (1 + |y|) := by
    let z (γ : ℝ) := (M q χ γ : ℝ) * (5 / 2) / ((5 / 2) ^ 2 + (y - γ) ^ 2)
    have hzH := Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
      hGRH q hq χ hp (5 / 2) y (by norm_num)
    have hz : Summable z := hzH.2.2.1
    have hEuler : (D q χ (pt (5 / 2) y)).re ≤ 2 := by
      apply WindowEuler.re_le
      change 2 ≤ (ConcFullWindowLimit.point (5 / 2) y).re
      rw [ConcFullWindowLimit.point_re]
      norm_num
    have hGamma : (G ((pt (5 / 2) y + a) / 2)).re ≤ Real.log (2 + 5 / 2 + |y|) + 3 :=
      AnchoredWindowGamma.gamma_bound (5 / 2) y a (by norm_num) ha
    have hLog : Real.log (2 + 5 / 2 + |y|) ≤ 7 / 2 + |y| := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 + 5 / 2 + |y|)
      linarith
    have hZ : (∑' γ, z γ) ≤ b + |y| / 2 := by
      have heq : (∑' γ, z γ) = (D q χ (pt (5 / 2) y)).re +
          Real.log ((q : ℝ) / Real.pi) / 2 + (G ((pt (5 / 2) y + a) / 2)).re / 2 :=
        hzH.2.2.2
      rw [heq]
      dsimp only [b]
      linarith only [hEuler, hGamma, hLog, le_abs_self (Real.log ((q : ℝ) / Real.pi))]
    have hsum := (habs y).of_nonneg_of_le (fun γ => norm_nonneg (cut R y γ)) (hcut R y)
    have hbound (γ : ℝ) : ‖cut R y γ‖ ≤ c * z γ :=
      (hcut R y γ).trans (ConcFullWindowLimit.term_bound hη hη' (M q χ γ))
    rw [hT]
    have hcorrection : ‖correction y‖ ≤ 5 :=
      ConcFullWindowLimit.gamma_correction η y a ha hη hη'
    calc
      _ ≤ 5 + ∑' γ, ‖cut R y γ‖ :=
        (norm_add_le _ _).trans (add_le_add hcorrection (norm_tsum_le_tsum_norm hsum))
      _ ≤ 5 + c * (∑' γ, z γ) := by
        rw [← tsum_mul_left]
        exact add_le_add le_rfl (hsum.tsum_le_tsum hbound (hz.mul_left c))
      _ ≤ 5 + c * (b + |y| / 2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hZ hc)
      _ ≤ C * (1 + |y|) := by
        dsimp only [C]
        have hExtra : 0 ≤ (5 + c * b) * |y| + c / 2 := by positivity
        nlinarith only [hExtra]
  have henvLim (y : ℝ) : ‖actual q χ η y‖ ≤ C * (1 + |y|) :=
    le_of_tendsto (tendsto_norm.comp (hpointwise y)) (Eventually.of_forall fun R => henv R y)
  have hK : StronglyMeasurable (K N j η θ) := by
    let F (p : ℝ × ℝ) : ℂ :=
      let x := Real.exp p.2 / (N : ℝ)
      let rate := (84 : ℂ) - 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I
      ((x ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) * Complex.exp (-rate * (x : ℂ)) *
        Complex.exp (((p.1 * p.2 : ℝ) : ℂ) * Complex.I)
    have hmF : Measurable F := by unfold F; fun_prop
    exact hmF.stronglyMeasurable.integral_prod_right'
  have hmeas (R : ℝ) (hR : 0 ≤ R) : AEStronglyMeasurable (T q χ R η) := by
    obtain ⟨hB, _, hFourier⟩ :=
      Conjectures.Goldbach.AlpogeRouteRatiosSqrtFiniteZeroLaplaceDensity hGRH q hq χ hp R η hR hη hη'
    let μ := volume.restrict (Set.Ioi (0 : ℝ))
    let phase (p : ℝ × ℝ) : ℂ := Complex.exp (-(((p.1 * p.2 : ℝ) : ℂ) * Complex.I))
    have hphase : Measurable phase := by unfold phase; fun_prop
    have hF : AEStronglyMeasurable (fun p : ℝ × ℝ => phase p * B q χ R η p.2)
        (volume.prod μ) := hphase.aestronglyMeasurable.mul hB.aestronglyMeasurable.comp_snd
    rw [show T q χ R η = fun y => ∫ u, phase (y, u) * B q χ R η u ∂μ from funext hFourier]
    exact hF.integral_prod_right'
  have hfullMeas : AEStronglyMeasurable (actual q χ η) :=
    (aemeasurable_of_tendsto_metrizable_ae atTop
      (fun n : ℕ => (hmeas (n : ℝ) (Nat.cast_nonneg n)).aemeasurable)
      (ae_of_all _ fun y => (hpointwise y).comp tendsto_natCast_atTop_atTop)).aestronglyMeasurable
  have hweight : Integrable (fun y : ℝ => (1 + |y|) * ‖K N j η θ y‖) :=
    (Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedOneVariableZeroInversion
      hGRH q N j hq hN χ hp 0 η θ le_rfl hη hη').1
  let bound (y : ℝ) := C * ((1 + |y|) * ‖K N j η θ y‖)
  have hint : Integrable bound := hweight.const_mul C
  have hdom {u : ℂ} {y : ℝ} (hu : ‖u‖ ≤ C * (1 + |y|)) : ‖u * K N j η θ y‖ ≤ bound y := by
    dsimp only [bound]
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  refine ⟨hint.mono' (hfullMeas.mul hK.aestronglyMeasurable)
      (ae_of_all _ fun y => hdom (henvLim y)), ?_⟩
  have hIntegral : Tendsto (fun R => ∫ y : ℝ, T q χ R η y * K N j η θ y) atTop
      (𝓝 (∫ y : ℝ, actual q χ η y * K N j η θ y)) :=
    tendsto_integral_filter_of_dominated_convergence bound
      ((eventually_ge_atTop (0 : ℝ)).mono fun R hR => (hmeas R hR).mul hK.aestronglyMeasurable)
      (Eventually.of_forall fun R => ae_of_all _ fun y => hdom (henv R y)) hint
      (ae_of_all _ fun y => (hpointwise y).mul_const _)
  apply (hIntegral.div_const (2 * (Real.pi : ℂ))).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact (Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedOneVariableZeroInversion
    hGRH q N j hq hN χ hp R η θ hR hη hη').2.symm

set_option maxHeartbeats 4000000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedFinitePrimeMomentTail : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let point := fun (u y : ℝ) => ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let G := fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z
    let P := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
      if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1
    let M := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
      (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) =>
      deriv χ.LFunction z / χ.LFunction z
    let K := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) =>
      (M q χ γ : ℂ)*((point u y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)
    let m := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R γ : ℝ) =>
      if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R then M q χ γ else 0
    let Z := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R u : ℝ) =>
      ∑' γ : ℝ, (m q χ R γ : ℂ)*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
    let B := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η u : ℝ) =>
      let a : ℝ := (P q χ).re
      let e := Real.exp (-η*u)-Real.exp (-(5/2)*u)
      let b := (Real.exp (-(1/2+a+η)*u)-Real.exp (-(3+a)*u))/(1-Real.exp (-2*u))
      (e : ℂ)*Z q χ R u+(b : ℂ)
    let T := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η y : ℝ) =>
      let a := P q χ
      let s := point η y
      let S := point (5/2) y
      (G ((S+a)/2)-G ((s+a)/2))/2 +
        ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R
          then K q χ η y γ else 0
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((x^64*Real.exp (84*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let J := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        B q χ R η u *
          ((x^(1+η+(j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))
    let K := fun (N j : ℕ) (η θ y : ℝ) =>
      ∫ u : ℝ,
        let x := Real.exp u/(N : ℝ)
        let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
        ((x^(1+η+(j : ℝ)) : ℝ) : ℂ)*Complex.exp (-rate*(x : ℂ))*
          Complex.exp (((y*u : ℝ) : ℂ)*Complex.I)
    let actual := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η y : ℝ) =>
      D q χ (point η y)-D q χ (point (5/2) y)
    let coeff := fun (q N j : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (η θ : ℝ) (n : ℕ) =>
      if n = 0 then 0 else
        let x := (n : ℝ)/(N : ℝ)
        let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
        χ (n : ZMod q)*
          ((((ArithmeticFunction.vonMangoldt n)/(Real.sqrt (n : ℝ)))*
              (1-(n : ℝ)^(η-5/2))*x^(j+1) : ℝ) : ℂ)*
          Complex.exp (-rate*(x : ℂ))
    let gammaMoment := fun j : ℕ => (j.factorial : ℝ)/(84 : ℝ)^(j+1)
    let A := fun j : ℕ => (j : ℝ)+1+5/2
    let Q := fun j k : ℕ =>
      (A j)^2*gammaMoment (j+k)+(2*A j+1)*91*gammaMoment (j+k+1)+91^2*gammaMoment (j+k+2)
    let tailConstant := fun (N j : ℕ) =>
      (5/2 : ℝ)*(1/(N : ℝ))^(j+1)*Real.exp (-84/(N : ℝ))+2*Q j 0
    GRH → ∀ (q N j : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (R η θ : ℝ), 2 ≤ R → 0 < η → η ≤ 1/16 → |θ| ≤ 1 →
        ‖(((N : ℝ)^η : ℝ) : ℂ)*J q N χ j R η θ+(∑' n : ℕ, coeff q N j χ η θ n)‖ ≤
          tailConstant N j*(2/R)*(4+Real.log ((q : ℝ)*(2+R))/2)) := by
  classical
  intro GRH point G P M D K₀ m Z B T sinc w W J K actual coeff gammaMoment A Q C
    hGRH q N j _ hq hN χ hp R η θ hR hη hη' hθ
  let zeros (γ : ℝ) : Prop := χ.completedLFunction (point 0 γ) = 0
  let n := M q χ
  let scale : ℝ := (N : ℝ) ^ η
  let x (u : ℝ) := Real.exp u / (N : ℝ)
  let p : ℝ := 1 + η + (j : ℝ)
  let d : ℝ := 5 / 2 - η
  let e (u : ℝ) := Real.exp (-η * u) - Real.exp (-(5 / 2) * u)
  let rate : ℂ := 84 - 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I
  let v (u : ℝ) := Complex.exp (-rate * (x u : ℂ))
  let ff (S u : ℝ) := (scale : ℂ) * (B q χ S η u * ((x u ^ p : ℝ) : ℂ) * v u)
  let packet (γ u : ℝ) :=
    ZeroKernelProfile.g (N : ℝ) ((j : ℝ) + 1) d θ u * WindowPropagation.phase (γ * u)
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hd : 0 ≤ d := by dsimp only [d]; linarith
  have hRpos : 0 < R := by linarith
  have hx (u : ℝ) : 0 < x u := div_pos (Real.exp_pos u) hn
  have hnormalize (u : ℝ) :
      scale * e u * x u ^ p = (1 - Real.exp (-d * u)) * x u ^ (j + 1) := by
    have hxsplit : x u ^ p = x u ^ (j + 1) * x u ^ η := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (hx u), Nat.cast_add, Nat.cast_one]
      congr 1
      dsimp only [p]
      ring
    have hscale : scale * x u ^ η = Real.exp (η * u) := by
      dsimp only [scale]
      rw [← Real.mul_rpow hn.le (hx u).le]
      have hX : (N : ℝ) * x u = Real.exp u := by dsimp only [x]; field_simp
      rw [hX, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
    have hexp : Real.exp (η * u) * e u = 1 - Real.exp (-d * u) := by
      dsimp only [e, d]
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add,
        show η * u + -η * u = 0 by ring, Real.exp_zero,
        show η * u + -(5 / 2) * u = -(5 / 2 - η) * u by ring]
    calc
      _ = (scale * x u ^ η) * e u * x u ^ (j + 1) := by rw [hxsplit]; ring
      _ = _ := by rw [hscale, hexp]
  have hpacket (γ u : ℝ) : packet γ u =
      (((1 - Real.exp (-d * u)) * x u ^ (j + 1) : ℝ) : ℂ) *
        v u * Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I) := by
    dsimp only [packet, WindowPropagation.phase, d, x, v, rate]
    rw [ZeroKernelProfile.g_eq hn]
  have hprofile (γ : ℝ) (hγ : γ ≠ 0) :
      IntegrableOn (packet γ) (Set.Ioi 0) ∧
      ‖∫ u in Set.Ioi (0 : ℝ), packet γ u‖ ≤ C N j / γ ^ 2 := by
    refine ⟨?_, ?_⟩
    · apply ZeroKernelAssembly.dominated (A := AnchoredDecay.E (N : ℝ) ((j : ℝ) + 1))
      · apply (ZeroKernelProfile.g_continuous _ _ _ _).mul
        unfold WindowPropagation.phase
        fun_prop
      · exact (ZeroKernelMoments.moments N j hN).1
      · intro u hu
        simpa only [packet, norm_mul, WindowPropagation.phase_norm, mul_one] using
          (ZeroKernelProfile.g_le (p := (j : ℝ) + 1) (θ := θ) hn hd hu)
    · simp only [hpacket]
      have hi := ((Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative
        N j η θ hN hη hη' hθ).2 γ).1
      dsimp only at hi
      rw [if_neg hγ] at hi
      exact hi.trans (min_le_right _ _)
  have hff (S : ℝ) : (∫ u in Set.Ioi (0 : ℝ), ff S u) = (scale : ℂ) * J q N χ j S η θ := by
    dsimp only [J]
    rw [← MeasureTheory.integral_const_mul]
    have hrate : -rate = -84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I := by
      dsimp only [rate]
      ring
    simp only [ff, x, p, v, hrate]
  have hχ : χ ≠ 1 := by
    intro h
    rw [h, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hp
    omega
  let L := 4 + Real.log ((q : ℝ) * (2 + R)) / 2
  let k (γ : ℝ) := (n γ : ℝ) * R / (R ^ 2 + γ ^ 2)
  have hHad := (Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
    hGRH q hq χ hp R 0 hRpos).2.2
  have hk : Summable k := by simpa only [k, n, zero_sub, neg_sq] using hHad.1
  have htotal : (∑' γ, k γ) ≤ L := by
    have heq : (∑' γ, k γ) =
        (D q χ (point R 0)).re + Real.log ((q : ℝ) / Real.pi) / 2 +
          (G ((point R 0 + P q χ) / 2)).re / 2 := by
      simpa only [k, n, zero_sub, neg_sq] using hHad.2
    rw [heq]
    have hEuler : (D q χ (point R 0)).re ≤ 2 := by
      apply WindowEuler.re_le
      dsimp only [point]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_zero, add_zero]
      linarith
    have hParity : P q χ = 0 ∨ P q χ = 1 := by dsimp only [P]; split <;> simp
    have hGamma : (G ((point R 0 + P q χ) / 2)).re ≤ Real.log (2 + R) + 3 := by
      simpa only [abs_zero, add_zero] using AnchoredWindowGamma.gamma_bound R 0 (P q χ) hR hParity
    have hqpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hlog := Real.log_le_log (show 0 < (q : ℝ) / Real.pi by positivity)
      (div_le_self hqpos.le (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi))
    dsimp only [L]
    rw [Real.log_mul hqpos.ne' (by positivity)]
    linarith only [hEuler, hGamma, hlog]
  have hC : 0 ≤ C N j := by
    have h := (hprofile 1 one_ne_zero).2
    simp only [one_pow, div_one] at h
    exact (norm_nonneg _).trans h
  have htail (S : ℝ) (hRS : R ≤ S) :
      ‖(scale : ℂ) * J q N χ j S η θ - (scale : ℂ) * J q N χ j R η θ‖ ≤
        C N j * (2 / R) * L := by
    have hfin : {γ : ℝ | zeros γ ∧ |γ| ≤ S}.Finite := by
      simpa only [zeros, sub_zero] using WindowFinite.finite χ hχ 0 S
    let V := hfin.toFinset.filter fun γ => R < |γ|
    have hV (γ : ℝ) (hγ : γ ∈ V) : R < |γ| := (Finset.mem_filter.mp hγ).2
    have hDifference (u : ℝ) : ff S u - ff R u = ∑ γ ∈ V, (n γ : ℂ) * packet γ u := by
      have hZ : Z q χ S u - Z q χ R u = ∑ γ ∈ V, (n γ : ℂ) * WindowPropagation.phase (γ * u) :=
        WindowPropagation.shell_difference zeros n R S hRS hfin u
      calc
        _ = ((scale * e u * x u ^ p : ℝ) : ℂ) * v u * (Z q χ S u - Z q χ R u) := by
          dsimp only [ff, B, e]
          push_cast
          ring
        _ = _ := by
          rw [hnormalize, hZ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [hpacket]
          unfold WindowPropagation.phase
          ring
    have hsum : (∑ γ ∈ V, k γ) ≤ L :=
      (hk.sum_le_tsum V (fun γ _ => by dsimp only [k]; positivity)).trans htotal
    rw [← hff S, ← hff R]
    apply WindowPropagation.shell_bound V n (ff S) (ff R) packet (C N j) R L
      hC hRpos hV hDifference _ hsum
    intro γ hγ
    exact hprofile γ (fun h => by have hh := hV γ hγ; rw [h, abs_zero] at hh; linarith)
  let limitValue := (∫ y : ℝ, actual q χ η y * K N j η θ y) / (2 * (Real.pi : ℂ))
  let primeSum := ∑' n : ℕ, coeff q N j χ η θ n
  have hLimit : Tendsto (fun S => J q N χ j S η θ) atTop (𝓝 limitValue) :=
    (full_window_limit hGRH q N j hq hN χ hp η θ hη hη').2
  have hident : (scale : ℂ) * limitValue = -primeSum := by
    dsimp only [limitValue, scale, primeSum]
    rw [← mul_div_assoc, ← div_mul_eq_mul_div]
    exact (Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedMomentVonMangoldt
      hGRH q N j hq hN χ hp η θ hη hη').2
  have hlim := ((hLimit.const_mul (scale : ℂ)).sub_const ((scale : ℂ) * J q N χ j R η θ)).norm
  have hFinal : ‖(scale : ℂ) * limitValue - (scale : ℂ) * J q N χ j R η θ‖ ≤
      C N j * (2 / R) * L := le_of_tendsto hlim ((eventually_ge_atTop R).mono htail)
  rw [hident] at hFinal
  have hneg : -primeSum - (scale : ℂ) * J q N χ j R η θ =
      -((scale : ℂ) * J q N χ j R η θ + primeSum) := by ring
  rw [hneg, norm_neg] at hFinal
  exact hFinal
