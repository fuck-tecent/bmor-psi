import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtRectangularArgumentPrincipleCount
import Conjectures.TriangleLogSaving.SB3.Wind
open MeasureTheory Set Complex
open scoped Real Topology
noncomputable section
private def Zr (x y : ℝ) : ℂ := (x : ℂ) + I * (y : ℂ)
private def boxR (a b l h : ℝ) := {w : ℂ | w.re ∈ Icc a b ∧ w.im ∈ Icc l h}
private def intR (a b l h : ℝ) := {w : ℂ | w.re ∈ Ioo a b ∧ w.im ∈ Ioo l h}
private def edgeR (a b l h : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x in a..b, f (Zr x l)) + I*(∫ y in l..h, f (Zr b y)) -
  (∫ x in a..b, f (Zr x h)) - I*(∫ y in l..h, f (Zr a y))
private def ldR (a : ℝ) (F : ℂ → ℂ) (z : ℂ) := (z - (a:ℂ)) * (deriv F z / F z)
private def poleR (w z : ℂ) : ℂ := 1/(z-w)


private lemma poleIntegral (a b l h : ℝ) (hab : a < b) (hlh : l < h)
    (w : ℂ) (hw : w ∈ intR a b l h) :
    edgeR a b l h (poleR w) = 2*(Real.pi:ℂ)*I := by
  classical
  let F : ℂ → ℂ := fun z => z - w
  have ha (z : ℂ) : AnalyticAt ℂ F z := by unfold F; fun_prop
  have hd (z : ℂ) : deriv F z = 1 := ((hasDerivAt_id' z).sub_const w).deriv
  have ho : analyticOrderAt F w = 1 :=
    (ha w).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (sub_self w) (by rw [hd]; exact one_ne_zero)
  have hb : ∀ z ∈ boxR a b l h, z ∉ intR a b l h → F z ≠ 0 := by
    intro z _ hz hz0
    have hzw : z = w := sub_eq_zero.mp hz0
    exact hz (hzw.symm ▸ hw)
  obtain ⟨ws, hws, hc⟩ :=
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtRectangularArgumentPrincipleCount
      F a b l h hab hlh (fun z _ => ha z) hb
  change (↑ws : Set ℂ) = {z ∈ intR a b l h | F z = 0} at hws
  have hsing : ws = {w} := by
    ext z
    change z ∈ (↑ws : Set ℂ) ↔ z ∈ ({w} : Finset ℂ)
    rw [hws, Set.mem_ofPred_eq, Finset.mem_singleton]
    exact ⟨fun hz => sub_eq_zero.mp hz.2, by rintro rfl; exact ⟨hw, sub_self _⟩⟩
  have hn : (2 : ℂ) * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hz (x y : ℝ) : (x:ℂ) + (y:ℂ)*I = Zr x y := by rw [Zr, mul_comm I]
  rw [hsing, Finset.sum_singleton, ho, ENat.toNat_one, Nat.cast_one,
    div_eq_iff hn, one_mul] at hc
  simp only [hd, hz] at hc
  exact hc



private def borderR (a b l h : ℝ) := boxR a b l h \ intR a b l h

private lemma pathSplitR (a b l h p q : ℝ) (P : ℝ → ℂ)
    (hp : Continuous P) (hpq : p < q)
    (hm : ∀ t ∈ Icc p q, P t ∈ borderR a b l h)
    (R : Finset ℂ) (hr : ∀ w ∈ R, w ∈ intR a b l h)
    (F G : ℂ → ℂ) (hG : DifferentiableOn ℂ G (boxR a b l h)) (W : ℂ → ℂ)
    (he : ∀ z ∈ borderR a b l h, F z = G z + ∑ w ∈ R, W w * poleR w z) :
    (∫ t in p..q, F (P t)) =
    (∫ t in p..q, G (P t)) + ∑ w ∈ R, W w * ∫ t in p..q, poleR w (P t) := by
  have hg : ContinuousOn (fun t => G (P t)) (Icc p q) :=
    hG.continuousOn.comp hp.continuousOn (fun t ht => (hm t ht).1)
  have hw (w : ℂ) (hR : w ∈ R) :
      ContinuousOn (fun t => W w * poleR w (P t)) (Icc p q) := by
    apply continuousOn_const.mul
    apply continuousOn_const.div (hp.continuousOn.sub continuousOn_const)
    intro t ht
    exact sub_ne_zero.mpr (fun e => (hm t ht).2 (e.symm ▸ hr w hR))
  have hh := continuousOn_finsetSum R hw
  calc
    _ = ∫ t in p..q, G (P t) + ∑ w ∈ R, W w * poleR w (P t) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hpq.le]
      exact fun t ht => he _ (hm t ht)
    _ = _ := by
      rw [intervalIntegral.integral_add (hg.intervalIntegrable_of_Icc hpq.le)
        (hh.intervalIntegrable_of_Icc hpq.le),
        intervalIntegral.integral_finsetSum (fun w hR => (hw w hR).intervalIntegrable_of_Icc hpq.le)]
      simp only [intervalIntegral.integral_const_mul]

private lemma splitR (a b l h : ℝ) (hab : a < b) (hlh : l < h)
    (R : Finset ℂ) (hr : ∀ w ∈ R, w ∈ intR a b l h)
    (F G : ℂ → ℂ) (hG : DifferentiableOn ℂ G (boxR a b l h)) (W : ℂ → ℂ)
    (he : ∀ z ∈ borderR a b l h, F z = G z + ∑ w ∈ R, W w * poleR w z) :
    edgeR a b l h F = ∑ w ∈ R, W w * (2 * (Real.pi:ℂ) * I) := by
  have hl (t : ℝ) (ht : t ∈ Icc a b) : Zr t l ∈ borderR a b l h := by
    simp [borderR, boxR, intR, Zr, hlh.le, ht.1, ht.2]
  have hu (t : ℝ) (ht : t ∈ Icc a b) : Zr t h ∈ borderR a b l h := by
    simp [borderR, boxR, intR, Zr, hlh.le, ht.1, ht.2]
  have ha (t : ℝ) (ht : t ∈ Icc l h) : Zr a t ∈ borderR a b l h := by
    simp [borderR, boxR, intR, Zr, hab.le, ht.1, ht.2]
  have hb (t : ℝ) (ht : t ∈ Icc l h) : Zr b t ∈ borderR a b l h := by
    simp [borderR, boxR, intR, Zr, hab.le, ht.1, ht.2]
  have hz : edgeR a b l h G = 0 := by
    have hh := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      G ((a:ℂ)+(l:ℂ)*I) ((b:ℂ)+(h:ℂ)*I)
      (by simpa [uIcc_of_le hab.le, uIcc_of_le hlh.le] using
        (show DifferentiableOn ℂ G (Icc a b ×ℂ Icc l h) from hG))
    unfold edgeR Zr
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add, smul_eq_mul] at hh
    simp_rw [mul_comm I (_ : ℂ)]
    linear_combination (norm := ring) hh
  calc
    _ = edgeR a b l h G + ∑ w ∈ R, W w * edgeR a b l h (poleR w) := by
      unfold edgeR
      rw [pathSplitR a b l h a b (fun x => Zr x l) (by unfold Zr; fun_prop) hab hl R hr F G hG W he,
        pathSplitR a b l h a b (fun x => Zr x h) (by unfold Zr; fun_prop) hab hu R hr F G hG W he,
        pathSplitR a b l h l h (Zr a) (by unfold Zr; fun_prop) hlh ha R hr F G hG W he,
        pathSplitR a b l h l h (Zr b) (by unfold Zr; fun_prop) hlh hb R hr F G hG W he]
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum,
        mul_left_comm I]
      ring
    _ = _ := by
      rw [hz, zero_add]
      exact Finset.sum_congr rfl (fun w hw => by rw [poleIntegral a b l h hab hlh w (hr w hw)])

private lemma logPath {f : ℝ → ℂ} {d : ℂ} {x : ℝ} (hd : HasDerivAt f d x)
    (hne : f x ≠ 0) :
    HasDerivAt (fun t => Real.log ‖f t‖) (d / f x).re x := by
  have h₂ := (hd.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))).div_const 2
  convert h₂ using 1
  · funext t
    rw [Real.log_pow, Nat.cast_ofNat]
    ring
  · rw [Complex.div_re, ← Complex.sq_norm, real_inner_eq_re_inner ℂ, RCLike.inner_apply]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

set_option maxHeartbeats 480000 in
private lemma horizR (F : ℂ → ℂ) (a b y : ℝ) (hab : a < b)
    (han : AnalyticOnNhd ℂ F univ) (hn : ∀ x ∈ Icc a b, F (Zr x y) ≠ 0) :
    (∫ x in a..b, ldR a F (Zr x y)).im =
      (∫ x in Icc a b, (x-a)*(deriv F (Zr x y)/F (Zr x y)).im) +
      y*(Real.log ‖F (Zr b y)‖ - Real.log ‖F (Zr a y)‖) := by
  let q : ℝ → ℂ := fun x => deriv F (Zr x y) / F (Zr x y)
  have hz : Continuous (fun x => Zr x y) := by unfold Zr; fun_prop
  have hq : ContinuousOn q (Icc a b) := by
    have hf : Continuous F := continuous_iff_continuousAt.mpr fun z =>
      (han z (mem_univ _)).continuousAt
    have hdF : Continuous (deriv F) := continuous_iff_continuousAt.mpr fun z =>
      (han z (mem_univ _)).deriv.continuousAt
    exact (hdF.comp hz).continuousOn.div (hf.comp hz).continuousOn hn
  have hr : ContinuousOn (fun x => (q x).re) (Icc a b) :=
    Complex.continuous_re.comp_continuousOn hq
  have hi : ContinuousOn (fun x => (q x).im) (Icc a b) :=
    Complex.continuous_im.comp_continuousOn hq
  have hd (x : ℝ) : HasDerivAt (fun t => F (Zr t y)) (deriv F (Zr x y)) x := by
    have ht : HasDerivAt (fun z : ℂ => F (z + I * (y : ℂ))) (deriv F (Zr x y)) (x : ℂ) := by
      have h := (han (Zr x y) (mem_univ _)).differentiableAt.hasDerivAt
      simpa only [Zr, Function.comp_def, mul_one] using!
        h.comp_of_eq (x : ℂ) ((hasDerivAt_id' (x : ℂ)).add_const (I * (y : ℂ))) rfl
    exact ht.comp_ofReal
  have hlog : (∫ x in Icc a b, (q x).re) =
      Real.log ‖F (Zr b y)‖ - Real.log ‖F (Zr a y)‖ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => Real.log ‖F (Zr x y)‖) ?_ (hr.intervalIntegrable_of_Icc hab.le)
    intro x hx
    rw [uIcc_of_le hab.le] at hx
    exact logPath (hd x) (hn x hx)
  have hu : IntegrableOn (fun x => ldR a F (Zr x y)) (Icc a b) :=
    ((hz.continuousOn.sub continuousOn_const).mul hq).integrableOn_Icc
  have hv : IntegrableOn (fun x => (x-a)*(q x).im) (Icc a b) :=
    ((continuousOn_id.sub continuousOn_const).mul hi).integrableOn_Icc
  have hw : IntegrableOn (fun x => y*(q x).re) (Icc a b) :=
    (continuousOn_const.mul hr).integrableOn_Icc
  rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫ x in Icc a b, (ldR a F (Zr x y)).im := (integral_im hu).symm
    _ = ∫ x in Icc a b, ((x-a)*(q x).im + y*(q x).re) := by
      refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
      change ((Zr x y - (a : ℂ)) * q x).im = _
      simp [Complex.mul_im, Zr]
    _ = _ := by rw [integral_add hv hw, integral_const_mul, hlog]



set_option maxHeartbeats 480000 in
private lemma vertR (F : ℂ → ℂ) (a x l h : ℝ) (hlh : l < h)
    (han : AnalyticOnNhd ℂ F univ)
    (hn : ∀ y ∈ Icc l h, F (Zr x y) ≠ 0) :
    (I*(∫ y in l..h, ldR a F (Zr x y))).im =
      (x-a)*(∫ y in Icc l h, (deriv F (Zr x y)/F (Zr x y)).re) +
      (h*Real.log ‖F (Zr x h)‖ - l*Real.log ‖F (Zr x l)‖) -
      ∫ y in Icc l h, Real.log ‖F (Zr x y)‖ := by
  let q := fun y : ℝ => deriv F (Zr x y) / F (Zr x y)
  let L := fun y : ℝ => Real.log ‖F (Zr x y)‖
  have hz : Continuous (Zr x) := by unfold Zr; fun_prop
  have hc : ContinuousOn (fun y => F (Zr x y)) (Icc l h) :=
    (han.continuous.comp hz).continuousOn
  have hq : ContinuousOn q (Icc l h) :=
    (han.deriv.continuous.comp hz).continuousOn.div hc hn
  have hL : ContinuousOn L (Icc l h) :=
    hc.norm.log fun y hy => norm_ne_zero_iff.mpr (hn y hy)
  have hr : ContinuousOn (fun y => (x-a)*(q y).re) (Icc l h) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hq)
  have hi : ContinuousOn (fun y => y*(q y).im) (Icc l h) :=
    continuousOn_id.mul (Complex.continuous_im.comp_continuousOn hq)
  have hd (y : ℝ) (hy : y ∈ uIcc l h) :
      HasDerivAt (fun t => t*L t) (L y - y*(q y).im) y := by
    rw [uIcc_of_le hlh.le] at hy
    have hz' : HasDerivAt (fun z : ℂ => (x:ℂ) + I*z) I (y:ℂ) := by
      simpa only [mul_one] using
        (((hasDerivAt_id' (y:ℂ)).const_mul I).const_add (x:ℂ))
    have hF : HasDerivAt F (deriv F (Zr x y)) (Zr x y) :=
      (han _ (mem_univ _)).differentiableAt.hasDerivAt
    have hdF : HasDerivAt (fun t => F (Zr x t)) (deriv F (Zr x y)*I) y :=
      (hF.comp_of_eq (y:ℂ) hz' rfl).comp_ofReal
    have hlog : HasDerivAt L (deriv F (Zr x y)*I / F (Zr x y)).re y :=
      logPath hdF (hn y hy)
    have he : (deriv F (Zr x y)*I / F (Zr x y)).re = -(q y).im := by
      rw [← div_mul_eq_mul_div]
      change (q y * I).re = _
      simp [Complex.mul_re]
    rw [he] at hlog
    simpa only [one_mul, mul_neg, sub_eq_add_neg, Pi.mul_def] using
      (hasDerivAt_id' y).mul hlog
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => t*L t) (f' := fun y => L y - y*(q y).im) hd
    ((hL.sub hi).intervalIntegrable_of_Icc hlh.le)
  rw [intervalIntegral.integral_of_le hlh.le, restrict_Ioc_eq_restrict_Icc,
    integral_sub hL.integrableOn_Icc hi.integrableOn_Icc] at hft
  have hld : ContinuousOn (fun y => ldR a F (Zr x y)) (Icc l h) :=
    (hz.sub continuous_const).continuousOn.mul hq
  have hreal : (∫ y in Icc l h, (ldR a F (Zr x y)).re) =
      (∫ y in Icc l h, ldR a F (Zr x y)).re :=
    integral_re (f := fun y => ldR a F (Zr x y)) hld.integrableOn_Icc
  have heq (y : ℝ) : (ldR a F (Zr x y)).re = (x-a)*(q y).re - y*(q y).im := by
    change ((Zr x y - (a:ℂ)) * q y).re = _
    simp [Zr, Complex.mul_re, Complex.mul_im]
  rw [intervalIntegral.integral_of_le hlh.le, restrict_Ioc_eq_restrict_Icc]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  rw [← hreal]
  simp_rw [heq]
  rw [integral_sub hr.integrableOn_Icc hi.integrableOn_Icc, integral_const_mul]
  change (x-a)*(∫ y in Icc l h, (q y).re) - (∫ y in Icc l h, y*(q y).im) =
    (x-a)*(∫ y in Icc l h, (q y).re) + (h*L h - l*L l) - ∫ y in Icc l h, L y
  rw [← hft]
  ring



set_option maxHeartbeats 680000 in
open Conjectures.TriangleLogSaving.SB3Aux in
private lemma weightedR (F : ℂ → ℂ) (a b l h : ℝ) (hab : a < b) (hlh : l < h)
    (han : AnalyticOnNhd ℂ F univ) (hn : ∀ z ∈ borderR a b l h, F z ≠ 0)
    (hne : ∃ z ∈ (univ : Set ℂ), F z ≠ 0) :
    ∃ R : Finset ℂ, (∀ w, w ∈ R ↔ w.re ∈ Icc a b ∧ w.im ∈ Icc l h ∧ F w = 0) ∧
      (edgeR a b l h (ldR a F)).im =
        2*Real.pi * (∑ w ∈ R, (analyticOrderNatAt F w:ℝ)*(w.re-a)) := by
  classical
  have hc : IsCompact (boxR a b l h) := isCompact_Icc.reProdIm isCompact_Icc
  have hfin := finite_zeros_on_compact isOpen_univ isPreconnected_univ han hc (subset_univ _) hne
  let R := hfin.toFinset
  have hr (w : ℂ) : w ∈ R ↔ w ∈ boxR a b l h ∧ F w = 0 := by
    simp [R]
  have hint (w : ℂ) (hw : w ∈ R) : w ∈ intR a b l h := by
    obtain ⟨hm,he⟩ := (hr w).mp hw
    exact Classical.byContradiction (fun hh => hn w ⟨hm,hh⟩ he)
  obtain ⟨g,hg,hf,hout,hin⟩ := factor_out_zeros isOpen_univ isPreconnected_univ han hne
    R (fun _ _ => mem_univ _)
  have hg0 (z : ℂ) (hz : z ∈ boxR a b l h) : g z ≠ 0 := by
    by_cases h : z ∈ R
    · exact hin z h
    · exact fun hg' => h ((hr z).mpr ⟨hz,(hout z (mem_univ _) h).mp hg'⟩)
  let m := fun w => analyticOrderNatAt F w
  let W := fun w : ℂ => (m w : ℂ)*(w-a)
  let G := fun z : ℂ => (z-(a:ℂ))*(deriv g z / g z) + ∑ w ∈ R, (m w : ℂ)
  have hG : DifferentiableOn ℂ G (boxR a b l h) := by
    intro z hz
    have hd := hg z (mem_univ _)
    exact ((((hasDerivAt_id' z).sub_const (a:ℂ)).differentiableAt.mul (hd.deriv.differentiableAt.div
      hd.differentiableAt (hg0 z hz))).add_const _).differentiableWithinAt
  have he (z : ℂ) (hz : z ∈ borderR a b l h) :
      ldR a F z = G z + ∑ w ∈ R, W w * poleR w z := by
    let p := fun w z : ℂ => (z-w)^m w
    have hnz (w : ℂ) (hw : w ∈ R) : z-w ≠ 0 :=
      sub_ne_zero.mpr (fun e => hz.2 (e.symm ▸ hint w hw))
    have hp (w : ℂ) (hw : w ∈ R) : p w z ≠ 0 := pow_ne_zero _ (hnz w hw)
    have hd (w : ℂ) (_ : w ∈ R) : DifferentiableAt ℂ (p w) z := by unfold p; fun_prop
    have hmul : F = g * ∏ w ∈ R, p w := by
      funext t
      rw [Pi.mul_apply, Finset.prod_apply]
      exact hf t (mem_univ _)
    have heq : logDeriv F z = logDeriv g z + ∑ w ∈ R, (m w:ℂ)*poleR w z := by
      rw [hmul, logDeriv_mul _ (hg0 z hz.1) (by rw [Finset.prod_apply]; exact Finset.prod_ne_zero_iff.mpr hp)
        (hg z (mem_univ _)).differentiableAt (.finsetProd hd), logDeriv_prod hp hd]
      congr 1
      refine Finset.sum_congr rfl (fun w hw => ?_)
      unfold p
      rw [logDeriv_fun_pow (f := fun y => y-w) (by fun_prop), logDeriv_apply,
        ((hasDerivAt_id' z).sub_const w).deriv]
      rfl
    change (z-a)*logDeriv F z = _
    rw [heq, mul_add, Finset.mul_sum]
    unfold G
    rw [add_assoc, ← Finset.sum_add_distrib]
    apply congrArg ((z-a)*logDeriv g z + ·)
    refine Finset.sum_congr rfl (fun w hw => ?_)
    unfold poleR W
    have hn' := hnz w hw
    field_simp
    ring
  refine ⟨R, fun w => (hr w).trans (and_assoc), ?_⟩
  rw [splitR a b l h hab hlh R hint (ldR a F) G hG W he, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  simp [W, m, Complex.mul_re]
  <;> ring

set_option maxHeartbeats 580000 in

theorem Conjectures.TriangleLogSaving.Am85 : (open MeasureTheory in
open scoped Classical in
∀ (K : ℕ) (a : ℕ → ℂ), 1 ≤ K → (∀ n ∈ Finset.Icc 1 K, ‖a n‖ = 1) →
 let F := fun z : ℂ => ∑ n ∈ Finset.Icc 1 K,
    a n * Complex.exp (-z*(Real.log n:ℂ))
 ∀ B T U : ℝ, 1/2 < B → T < U →
 let z := fun x t : ℝ => (x:ℂ) + Complex.I*t
 let J := Set.Icc (1/2:ℝ) B
 let I := Set.Icc T U
 (∀ t ∈ I, F (z (1/2) t) ≠ 0 ∧ F (z B t) ≠ 0) →
 (∀ x ∈ J, F (z x T) ≠ 0 ∧ F (z x U) ≠ 0) →
 let H := fun t : ℝ => ∫ x in J, (x-1/2)*(deriv F (z x t)/F (z x t)).im
 ∃ R : Finset ℂ, (∀ w : ℂ, w ∈ R ↔ w.re ∈ J ∧ w.im ∈ I ∧ F w = 0) ∧
 2*Real.pi*(∑ w ∈ R, (analyticOrderNatAt F w:ℝ)*(w.re-1/2)) =
 (∫ t in I, Real.log ‖F (z (1/2) t)‖ - Real.log ‖F (z B t)‖) + H T - H U
 + (B-1/2)*(∫ t in I, (deriv F (z B t)/F (z B t)).re)) := by
  intro K a hK ha F B T U hB hTU z J I hV hH H
  have han : AnalyticOnNhd ℂ F univ := by
    intro w _
    unfold F
    fun_prop
  have h0 : ∀ w ∈ borderR (1/2) B T U, F w ≠ 0 := by
    intro w hw
    have hx := hw.1.1
    have hy := hw.1.2
    have he : z w.re w.im = w := by simp [z, mul_comm Complex.I]
    have hd : w.re = 1/2 ∨ w.re = B ∨ w.im = T ∨ w.im = U := by
      by_contra! h
      exact hw.2 ⟨⟨lt_of_le_of_ne hx.1 h.1.symm,lt_of_le_of_ne hx.2 h.2.1⟩,
        ⟨lt_of_le_of_ne hy.1 h.2.2.1.symm,lt_of_le_of_ne hy.2 h.2.2.2⟩⟩
    rw [← he]
    rcases hd with h|h|h|h
    · rw [h]; exact (hV _ hy).1
    · rw [h]; exact (hV _ hy).2
    · rw [h]; exact (hH _ hx).1
    · rw [h]; exact (hH _ hx).2
  obtain ⟨R,hr,he⟩ := weightedR F (1/2) B T U hB hTU han h0
    ⟨z (1/2) T,mem_univ _,(hV T ⟨le_rfl,hTU.le⟩).1⟩
  refine ⟨R,hr,?_⟩
  have hlog (x : ℝ) (hx : ∀ y ∈ I, F (Zr x y) ≠ 0) :
      IntegrableOn (fun t => Real.log ‖F (Zr x t)‖) I := by
    have hc : Continuous (fun y => F (Zr x y)) :=
      han.continuous.comp (show Continuous (Zr x) by unfold Zr; fun_prop)
    exact (hc.norm.continuousOn.log (fun y hy => norm_ne_zero_iff.mpr (hx y hy))).integrableOn_Icc
  have hl : ∀ t ∈ I, F (Zr (1/2) t) ≠ 0 := fun t ht => (hV t ht).1
  have hr' : ∀ t ∈ I, F (Zr B t) ≠ 0 := fun t ht => (hV t ht).2
  rw [← he]
  unfold edgeR
  rw [Complex.sub_im, Complex.sub_im, Complex.add_im,
    horizR F _ B T hB han (fun x hx => (hH x hx).1),
    horizR F _ B U hB han (fun x hx => (hH x hx).2),
    vertR F _ B T U hTU han hr', vertR F _ _ T U hTU han hl]
  have hd := integral_sub (hlog (1/2) hl) (hlog B hr')
  change (∫ t in I, Real.log ‖F (z (1/2) t)‖ - Real.log ‖F (z B t)‖) =
    (∫ t in I, Real.log ‖F (z (1/2) t)‖) - ∫ t in I, Real.log ‖F (z B t)‖ at hd
  rw [hd]
  unfold H J I z Zr
  ring
