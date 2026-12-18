import Mathlib
import Conjectures.TriangleLogSaving.Am91a
open MeasureTheory Set Harm91
open scoped Real ComplexConjugate
noncomputable section
private def Q (p q : ℝ) (x : ℝ × ℝ) : ℂ :=
  1+(p:ℂ)*E (2*Real.pi*x.1)+(q:ℂ)*E (2*Real.pi*x.2)
private def P (p q : ℝ) (x : ℝ × ℝ) := Q p q x / star (Q p q x)
private def boxU := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
private def cf (p q : ℝ) (j k : ℤ) := ∫ x in boxU, P p q x *
  E (-2*Real.pi*((j:ℝ)*x.1+(k:ℝ)*x.2))
private def outerW (p q t : ℝ) : ℂ := q / (1-(p:ℂ)*E (-t))
private def innerW (p q t : ℝ) : ℂ := (1-(p:ℂ)*E t)/q
private def mixW (p q t : ℝ) : ℂ :=
  if ‖1-(p:ℂ)*E t‖ ≤ q then innerW p q t else outerW p q t
private def aa : ℝ := (Real.sqrt 2)⁻¹
private def bb : ℝ := (Real.sqrt 3)⁻¹
private def vv : ℝ := Real.sqrt 23/12
private def al : ℝ := Real.arccos (7 * Real.sqrt 2 / 12)
private def be : ℝ := Real.arccos (5 * Real.sqrt 3 / 12)
private def v01 (_p q a b v : ℝ) := q^2 + ((1-q^2)*a-v-q^2*b)/Real.pi
private def v11 (p q a b v : ℝ) := (p^2*a+q^2*b-v)/Real.pi


private lemma phaseInt (p q : ℝ) : IntegrableOn (P p q) boxU := by
  have hm : Measurable (P p q) := by unfold P Q E; fun_prop
  have hi : IntegrableOn (fun _ : ℝ × ℝ => (1:ℝ)) boxU :=
    continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine hi.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [P, norm_div, norm_star]
  exact div_self_le_one _

private lemma phaseWeight (p q : ℝ) (j k : ℤ) : IntegrableOn
    (fun x : ℝ × ℝ => P p q x * E (-2*Real.pi*((j:ℝ)*x.1+(k:ℝ)*x.2))) boxU := by
  have h : Continuous (fun x : ℝ × ℝ => E (-2*Real.pi*((j:ℝ)*x.1+(k:ℝ)*x.2))) := by
    unfold E
    fun_prop
  have hi := phaseInt p q
  unfold IntegrableOn at hi ⊢
  exact hi.mul_bdd (c := 1) h.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (E_norm _).le)

private lemma am91b_add (x y : ℝ) : E (x+y) = E x * E y := by
  rw [E, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

private lemma am91b_shift (x : ℝ) : E (x-Real.pi) = -E x := by
  have hp : E (-Real.pi) = -1 := by
    rw [E, Complex.ofReal_neg, mul_neg, mul_comm Complex.I, Complex.exp_neg_pi_mul_I]
  rw [sub_eq_add_neg, am91b_add, hp, mul_neg_one]

private lemma am91b_avg (f : ℝ → ℂ) :
    (∫ y in Icc (0:ℝ) 1, f (2*Real.pi*y)) = av f := by
  have hp : 0 < 2*Real.pi := by positivity
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left f hp.ne', mul_zero, mul_one,
    intervalIntegral.integral_of_le hp.le, ← integral_Icc_eq_integral_Ioc,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [av, J, div_eq_inv_mul]

private lemma am91b_center (f : ℝ → ℂ) :
    (∫ x in Icc (0:ℝ) 1, f (2*Real.pi*x-Real.pi)) =
      (∫ t in (-Real.pi)..Real.pi, f t) / (2*Real.pi:ℂ) := by
  have hp : 0 < 2*Real.pi := by positivity
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_sub f hp.ne' Real.pi, mul_zero, zero_sub, mul_one,
    show 2*Real.pi-Real.pi = Real.pi by ring,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
    div_eq_inv_mul]

private lemma slice (p q : ℝ) (hq : 0 < q) :
    cf p q 0 1 = (∫ t in (-Real.pi)..Real.pi, mixW p q t) / (2*Real.pi:ℂ) ∧
    cf p q 1 1 = (∫ t in (-Real.pi)..Real.pi, (-E (-t))*mixW p q t) / (2*Real.pi:ℂ) := by
  have hinner (x : ℝ) : av (W (1+(p:ℂ)*E (2*Real.pi*x)) q) =
      mixW p q (2*Real.pi*x-Real.pi) := by
    rw [(Harm91.main _ _ hq).2, mixW, innerW, outerW]
    have he (t : ℝ) : E (-t) = star (E t) := by
      rw [E_neg, Complex.star_def, E_conj]
    have hac (t : ℝ) : star (1+(p:ℂ)*E t) = 1+(p:ℂ)*star (E t) := by
      rw [Complex.star_def, map_add, map_one, map_mul, Complex.conj_ofReal]
    rw [he, am91b_shift, mul_neg, sub_neg_eq_add, star_neg, mul_neg, sub_neg_eq_add, hac]
  have hslice (j : ℤ) : cf p q j 1 =
      ∫ x in Icc (0:ℝ) 1, E (-2*Real.pi*((j:ℝ)*x))*mixW p q (2*Real.pi*x-Real.pi) := by
    unfold cf boxU
    rw [Measure.volume_eq_prod, setIntegral_prod (μ := volume) (ν := volume)
      (s := Icc (0:ℝ) 1) (t := Icc (0:ℝ) 1) _ (phaseWeight p q j 1)]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    rw [← hinner, ← am91b_avg, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    change P p q (x,y) * E (-2*Real.pi*((j:ℝ)*x+((1:ℤ):ℝ)*y)) =
      E (-2*Real.pi*((j:ℝ)*x)) * W (1+(p:ℂ)*E (2*Real.pi*x)) q (2*Real.pi*y)
    rw [show -2*Real.pi*((j:ℝ)*x+((1:ℤ):ℝ)*y) =
      -2*Real.pi*((j:ℝ)*x) + -(2*Real.pi*y) by push_cast; ring, am91b_add]
    exact mul_left_comm _ _ _
  constructor
  · rw [hslice 0, ← am91b_center (mixW p q)]
    simp only [Int.cast_zero, zero_mul, mul_zero, show E 0 = 1 by simp [E], one_mul]
  · rw [hslice 1, ← am91b_center (fun t => (-E (-t))*mixW p q t)]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    have he : E (-(2*Real.pi*x-Real.pi)) = -E (-2*Real.pi*x) := by
      rw [E_neg, am91b_shift, inv_neg, ← E_neg, show -(2*Real.pi*x) = -2*Real.pi*x by ring]
    simp only [Int.cast_one, one_mul, he, neg_neg]



private lemma partFormula (f g G : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b)
    (hc : Continuous g) (hd : ∀ x, HasDerivAt G (g x) x)
    (he : ∀ x ∈ Ioo a b, f x = g x) :
    IntervalIntegrable f volume a b ∧ (∫ t in a..b, f t) = G b - G a := by
  have hi : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    exact (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun x hx => (he x hx).symm) measurableSet_Ioo
  exact ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (HasDerivAt.continuousOn fun x _ => hd x) (fun x hx => he x hx ▸ hd x) hi⟩

private lemma threePieces (f u v U V : ℝ → ℂ) (a : ℝ) (ha : 0 < a) (ha' : a < π)
    (hu : Continuous u) (hv : Continuous v)
    (hU : ∀ x, HasDerivAt U (u x) x) (hV : ∀ x, HasDerivAt V (v x) x)
    (he : ∀ x, |x| < a → f x = u x)
    (ho : ∀ x, a < |x| → |x| < π → f x = v x) :
    (∫ t in (-π)..π, f t) = V (-a) - V (-π) + (U a - U (-a)) + (V π - V a) := by
  obtain ⟨hi,hj⟩ := partFormula f v V (neg_le_neg ha'.le) hv hV (by
    intro x hx
    rw [mem_Ioo] at hx
    exact ho x (by rw [abs_of_neg (by linarith)]; linarith) (abs_lt.mpr ⟨hx.1, by linarith⟩))
  obtain ⟨hk,hl⟩ := partFormula f u U (neg_le_self ha.le) hu hU (fun x hx => he x (abs_lt.mpr hx))
  obtain ⟨hm,hn⟩ := partFormula f v V ha'.le hv hV (by
    intro x hx
    rw [mem_Ioo] at hx
    exact ho x (by rw [abs_of_pos (by linarith)]; exact hx.1) (abs_lt.mpr ⟨by linarith,hx.2⟩))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.trans hk) hm,
    ← intervalIntegral.integral_add_adjacent_intervals hi hk, hj, hl, hn]

private lemma branchRule (p q a : ℝ) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (ha' : a < π) (he : 2*p*Real.cos a = 1+p^2-q^2) (x : ℝ) :
    (|x| < a → mixW p q x = innerW p q x) ∧
    (a < |x| → |x| < π → mixW p q x = outerW p q x) := by
  have hn : ‖1-(p:ℂ)*E x‖^2 = 1+p^2-2*p*Real.cos |x| := by
    rw [Complex.sq_norm, Complex.normSq_apply, Real.cos_abs]
    simp [E, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    nlinarith [congrArg (fun t : ℝ => p^2*t) (Real.sin_sq_add_cos_sq x)]
  unfold mixW
  constructor
  · intro h
    have hh := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg x) ha'.le h
    apply ite_eq_left
    nlinarith [mul_lt_mul_of_pos_left hh hp]
  · intro h h'
    have hh := Real.cos_lt_cos_of_nonneg_of_le_pi ha.le h'.le h
    apply ite_eq_right
    nlinarith [mul_lt_mul_of_pos_left hh hp, norm_nonneg (1-(p:ℂ)*E x)]


private def U0 (p q t : ℝ) : ℂ :=
  ((t:ℂ)+(p:ℂ)*Complex.I*E t)/q
private def U1 (p q t : ℝ) : ℂ :=
  ((p:ℂ)*t-Complex.I*E (-t))/q
private def V0 (p q t : ℝ) : ℂ :=
  (q:ℂ)*((t:ℂ)-Complex.I*Complex.log (1-(p:ℂ)*E (-t)))
private def V1 (p q t : ℝ) : ℂ :=
  (q:ℂ)/p * Complex.I * Complex.log (1-(p:ℂ)*E (-t))

private lemma rightHP (p t : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    0 < (1-(p:ℂ)*E (-t)).re := by
  rw [Complex.sub_re, Complex.one_re]
  apply sub_pos.mpr
  refine (Complex.re_le_norm _).trans_lt ?_
  rwa [norm_mul, E_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]

private lemma primLine (t : ℝ) : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 t := by
  simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp

private lemma primE (t : ℝ) : HasDerivAt E (Complex.I*E t) t := by
  have hd := ((primLine t).const_mul Complex.I).cexp
  rw [mul_one] at hd
  rw [mul_comm Complex.I (E t)]
  exact hd

private lemma primENeg (t : ℝ) :
    HasDerivAt (fun x : ℝ => E (-x)) (-(Complex.I*E (-t))) t := by
  have ht : HasDerivAt (fun x : ℝ => ((-x:ℝ):ℂ)) (-1:ℂ) t := by
    simp only [Complex.ofReal_neg]
    exact (primLine t).neg
  have hd := (ht.const_mul Complex.I).cexp
  rw [mul_neg Complex.I (1:ℂ), mul_one, mul_neg _ Complex.I] at hd
  rw [mul_comm Complex.I (E (-t))]
  exact hd

private lemma primILog (p t : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun x : ℝ => Complex.I*Complex.log (1-(p:ℂ)*E (-x)))
      (-((p:ℂ)*E (-t))/(1-(p:ℂ)*E (-t))) t := by
  have hs : 1-(p:ℂ)*E (-t) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (rightHP p t hp hp1))
  have hd := ((primENeg t).const_mul (p:ℂ)).const_sub (1:ℂ)
  have hl := (hd.clog_real hs).const_mul Complex.I
  convert hl using 1
  rw [← mul_div_assoc, mul_neg (p:ℂ), neg_neg, mul_left_comm Complex.I (p:ℂ),
    ← mul_assoc Complex.I, Complex.I_mul_I]
  ring

private lemma derivU0 (p q t : ℝ) (_hp : 0 < p) (_hp1 : p < 1) (_hq : 0 < q) :
    HasDerivAt (U0 p q) (innerW p q t) t := by
  have hd := ((primLine t).add ((primE t).const_mul ((p:ℂ)*Complex.I))).div_const (q:ℂ)
  rw [mul_assoc (p:ℂ) Complex.I (Complex.I*E t), ← mul_assoc Complex.I,
    Complex.I_mul_I, neg_one_mul, mul_neg, ← sub_eq_add_neg] at hd
  exact hd

private lemma derivU1 (p q t : ℝ) (_hp : 0 < p) (_hp1 : p < 1) (_hq : 0 < q) :
    HasDerivAt (U1 p q) ((-E (-t))*innerW p q t) t := by
  have hd := (((primLine t).const_mul (p:ℂ)).sub
    ((primENeg t).const_mul Complex.I)).div_const (q:ℂ)
  rw [mul_one, mul_neg, ← mul_assoc Complex.I, Complex.I_mul_I, neg_one_mul, neg_neg] at hd
  have he : E (-t) * E t = 1 := by rw [E_neg, inv_mul_cancel₀ (E_ne t)]
  rw [innerW, ← mul_div_assoc, mul_sub, mul_one, neg_mul, mul_left_comm (E (-t)),
    he, mul_one, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  exact hd

private lemma derivV0 (p q t : ℝ) (hp : 0 < p) (hp1 : p < 1) (_hq : 0 < q) :
    HasDerivAt (V0 p q) (outerW p q t) t := by
  have hn : 1-(p:ℂ)*E (-t) ≠ 0 := Complex.slitPlane_ne_zero
    (Complex.mem_slitPlane_iff.mpr (Or.inl (rightHP p t hp hp1)))
  have hd := ((primLine t).sub (primILog p t hp hp1)).const_mul (q:ℂ)
  have hfun : V0 p q = fun y => (q:ℂ)*((fun x : ℝ => (x:ℂ)) - fun x => Complex.I*Complex.log (1-(p:ℂ)*E (-x))) y := rfl
  rw [hfun]
  convert hd using 1
  unfold outerW
  field_simp
  ring

private lemma derivV1 (p q t : ℝ) (hp : 0 < p) (hp1 : p < 1) (_hq : 0 < q) :
    HasDerivAt (V1 p q) ((-E (-t))*outerW p q t) t := by
  have hpc : (p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hn : 1-(p:ℂ)*E (-t) ≠ 0 := Complex.slitPlane_ne_zero
    (Complex.mem_slitPlane_iff.mpr (Or.inl (rightHP p t hp hp1)))
  have he : V1 p q = fun x => (q:ℂ)/p * (Complex.I * Complex.log (1-(p:ℂ)*E (-x))) := by
    funext x
    rw [V1, mul_assoc]
  rw [he]
  convert (primILog p t hp hp1).const_mul ((q:ℂ)/p) using 1
  unfold outerW
  field_simp

private lemma vBounds : 0.3996 < vv ∧ vv < 0.3997 ∧ vv^2 = 23/144 := by
  have hv : 0 < vv := by unfold vv; positivity
  have h : vv^2 = 23/144 := by
    unfold vv
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 23)]
    norm_num
  exact ⟨(sq_lt_sq₀ (by norm_num) hv.le).mp (by rw [h]; norm_num),
    (sq_lt_sq₀ hv.le (by norm_num)).mp (by rw [h]; norm_num), h⟩

private lemma nsq (p t : ℝ) (hp : 0 < p) (ht : 0 < t) (ht' : t < Real.pi)
    (h : p^2 - (p * Real.cos t)^2 = 23/144) : p * Real.sin t = vv := by
  apply (sq_eq_sq₀ (mul_nonneg hp.le (Real.sin_pos_of_pos_of_lt_pi ht ht').le)
    (by unfold vv; positivity)).mp
  have h₁ : (p * Real.sin t)^2 + (p * Real.cos t)^2 = p^2 := by
    rw [mul_pow, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]
  linarith only [h₁, h, vBounds.2.2]

set_option maxHeartbeats 600000 in
private lemma nums :
    0 < aa ∧ aa < 1 ∧ 0 < bb ∧ bb < 1 ∧ 0 < al ∧ al < Real.pi ∧
    0 < be ∧ be < Real.pi ∧ aa * Real.cos al = 7/12 ∧ bb * Real.cos be = 5/12 ∧
    aa * Real.sin al = vv ∧ bb * Real.sin be = vv ∧ aa^2 = 1/2 ∧ bb^2 = 1/3 := by
  have hp : 0 < aa := by unfold aa; positivity
  have hq : 0 < bb := by unfold bb; positivity
  have hp2 : aa^2 = 1/2 := by
    unfold aa
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hq2 : bb^2 = 1/3 := by
    unfold bb
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_div]
  have ha : 7 * Real.sqrt 2 / 12 < 1 := by
    apply (sq_lt_sq₀ (by positivity) zero_le_one).mp
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hb : 5 * Real.sqrt 3 / 12 < 1 := by
    apply (sq_lt_sq₀ (by positivity) zero_le_one).mp
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have ha' : -1 < 7 * Real.sqrt 2 / 12 := by linarith [Real.sqrt_nonneg 2]
  have hb' : -1 < 5 * Real.sqrt 3 / 12 := by linarith [Real.sqrt_nonneg 3]
  have hal : 0 < al := Real.arccos_pos.mpr ha
  have hbe : 0 < be := Real.arccos_pos.mpr hb
  have hal' : al < Real.pi := Real.arccos_lt_pi.mpr ha'
  have hbe' : be < Real.pi := Real.arccos_lt_pi.mpr hb'
  have hca : aa * Real.cos al = 7/12 := by
    unfold aa al
    rw [Real.cos_arccos ha'.le ha.le]
    field_simp
  have hcb : bb * Real.cos be = 5/12 := by
    unfold bb be
    rw [Real.cos_arccos hb'.le hb.le]
    field_simp
  refine ⟨hp, ?_, hq, ?_, hal, hal', hbe, hbe', hca, hcb, nsq aa al hp hal hal' ?_,
    nsq bb be hq hbe hbe' ?_, hp2, hq2⟩
  · exact (sq_lt_sq₀ hp.le zero_le_one).mp (by rw [hp2]; norm_num)
  · exact (sq_lt_sq₀ hq.le zero_le_one).mp (by rw [hq2]; norm_num)
  · rw [hp2, hca]; norm_num
  · rw [hq2, hcb]; norm_num

private lemma subAngle (x u w : ℝ) (hx : 0 < x) (hx' : x ≤ Real.pi / 2)
    (hu : 0 < u) (hw' : w ≤ Real.pi / 2) (hw : 0 ≤ w)
    (h : w < Real.sin (Real.pi / 4 - x))
    (h' : Real.sin (Real.pi / 4 - x) < u - u^3/6) :
    Real.pi / 4 - u < x ∧ x < Real.pi / 4 - w := by
  have hp := Real.pi_pos
  constructor
  · by_contra! he
    have hle := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2) ≤ u by linarith) (show Real.pi/4-x ≤ Real.pi/2 by linarith)
      (show u ≤ Real.pi/4-x by linarith)
    linarith only [hle, Real.sin_gt_sub_cube hu, h']
  · by_contra! he
    have hle := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2) ≤ Real.pi/4-x by linarith)
      hw'
      (show Real.pi/4-x ≤ w by linarith)
    linarith only [hle, Real.sin_le hw, h]

set_option maxHeartbeats 700000 in
private lemma nAngles :
    0.600 < al ∧ al < 0.602 ∧ 0.764 < be ∧ be < 0.765 := by
  obtain ⟨hp, _, hq, _, ha, _, hb, _, hca, hcb, hsa, hsb, hp2, hq2⟩ := nums
  obtain ⟨hl,hu,_⟩ := vBounds
  have hroot : Real.sqrt 2 / 2 = aa := by
    unfold aa
    have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    field_simp
    nlinarith
  have hA : Real.sin (Real.pi/4-al) = 7/12-vv := by
    rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four, hroot, hca, hsa]
  have hB : bb * Real.sin (Real.pi/4-be) = aa*(5/12-vv) := by
    rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four, hroot, ← hcb, ← hsb]
    ring
  have hpL : 0.707 < aa := (sq_lt_sq₀ (by norm_num) hp.le).mp (by rw [hp2]; norm_num)
  have hpU : aa < 0.708 := (sq_lt_sq₀ hp.le (by norm_num)).mp (by rw [hp2]; norm_num)
  have hqL : 0.577 < bb := (sq_lt_sq₀ (by norm_num) hq.le).mp (by rw [hq2]; norm_num)
  have hqU : bb < 0.578 := (sq_lt_sq₀ hq.le (by norm_num)).mp (by rw [hq2]; norm_num)
  have hlB : 0.0205 < Real.sin (Real.pi/4-be) := by
    apply lt_of_mul_lt_mul_left _ hq.le
    rw [hB, mul_sub]
    linarith only [hqU,hpL,mul_lt_mul_of_pos_left hu hp]
  have huB : Real.sin (Real.pi/4-be) < 0.021 - (0.021:ℝ)^3/6 := by
    apply lt_of_mul_lt_mul_left _ hq.le
    rw [hB, mul_sub]
    linarith only [hqL,hpU,mul_lt_mul_of_pos_left hl hp]
  have hlo := Real.pi_gt_d4
  have hup := Real.pi_lt_d4
  have hα : al ≤ Real.pi / 2 := by unfold al; rw [Real.arccos_le_pi_div_two]; positivity
  have hβ : be ≤ Real.pi / 2 := by unfold be; rw [Real.arccos_le_pi_div_two]; positivity
  obtain ⟨ma,na⟩ := subAngle al 0.185 0.1835 ha hα (by norm_num) (by linarith only [hlo])
    (by norm_num) (by rw [hA]; linarith only [hu]) (by rw [hA]; linarith only [hl])
  obtain ⟨mb,nb⟩ := subAngle be 0.021 0.0205 hb hβ (by norm_num) (by linarith only [hlo])
    (by norm_num) hlB huB
  exact ⟨by linarith only [ma,hlo], by linarith only [na,hup],
    by linarith only [mb,hlo], by linarith only [nb,hup]⟩

set_option maxHeartbeats 600000 in
private lemma numeric :
    (1 - v01 aa bb al be vv - v01 bb aa be al vv) * v11 aa bb al be vv -
    v01 aa bb al be vv * v01 bb aa be al vv < -(1/5:ℝ)*aa*bb := by
  obtain ⟨hp, _, hq, _, _, _, _, _, _, _, _, _, hp2, hq2⟩ := nums
  obtain ⟨ma,na,mb,nb⟩ := nAngles
  obtain ⟨hl,hu,_⟩ := vBounds
  have hπ := Real.pi_gt_d4
  have hpq : aa * bb < 0.409 := by
    apply (sq_lt_sq₀ (mul_nonneg hp.le hq.le) (by norm_num)).mp
    rw [mul_pow,hp2,hq2]
    norm_num
  have hx : 0.252 ≤ v01 aa bb al be vv := by
    unfold v01
    rw [hq2, ← sub_le_iff_le_add', le_div_iff₀ Real.pi_pos]
    linarith only [ma,nb,hu,hπ]
  have hy : 0.398 ≤ v01 bb aa be al vv := by
    unfold v01
    rw [hp2, ← sub_le_iff_le_add', le_div_iff₀ Real.pi_pos]
    linarith only [mb,na,hu,hπ]
  have hz : 0 ≤ v11 aa bb al be vv := by
    unfold v11
    rw [hp2,hq2]
    exact div_nonneg (by linarith only [ma,mb,hu]) Real.pi_pos.le
  have hz' : v11 aa bb al be vv ≤ 0.05 := by
    unfold v11
    rw [hp2,hq2,div_le_iff₀ Real.pi_pos]
    linarith only [na,nb,hl,hπ]
  have hxy := mul_le_mul hx hy (by norm_num) (by linarith only [hx])
  have ht := mul_le_mul (show 1 - v01 aa bb al be vv - v01 bb aa be al vv ≤ 0.35 by
    linarith only [hx,hy]) hz' hz (by norm_num)
  rw [mul_assoc (-(1/5:ℝ))]
  linarith only [ht,hxy,hpq]



private lemma arcLog (p q a b : ℝ) (hq : 0 < q) (hb : 0 < b) (hb' : b < π)
    (hc : p*Real.cos a+q*Real.cos b = 1)
    (hs : p*Real.sin a = q*Real.sin b) :
    Complex.log (1-(p:ℂ)*E (-a)) = Complex.log q + Complex.I*b ∧
    Complex.log (1-(p:ℂ)*E a) = Complex.log q - Complex.I*b := by
  have he (t : ℝ) : E t = (Real.cos t : ℂ) + Real.sin t * Complex.I := by
    rw [E, mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hl (t : ℝ) (ht : -π < t) (ht' : t < π) :
      Complex.log ((q:ℂ)*E t) = Complex.log q + Complex.I*t := by
    rw [Complex.log_ofReal_mul hq (E_ne t)]
    unfold E
    rw [Complex.log_exp (by simpa) (by simpa using ht'.le), Complex.ofReal_log hq.le]
  have hm : 1-(p:ℂ)*E (-a) = (q:ℂ)*E b := by
    rw [he, he, Real.cos_neg, Real.sin_neg]
    apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin] <;> linarith
  have hn : 1-(p:ℂ)*E a = (q:ℂ)*E (-b) := by
    rw [he, he, Real.cos_neg, Real.sin_neg]
    apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin] <;> linarith
  rw [hm,hn,hl b (by linarith) hb', hl (-b) (by linarith) (by linarith),
    Complex.ofReal_neg, mul_neg, ← sub_eq_add_neg]
  exact ⟨rfl,rfl⟩


set_option maxHeartbeats 1300000 in
private lemma cfExact (p q a b v : ℝ) (hp : 0 < p) (hp' : p < 1) (hq : 0 < q)
    (ha : 0 < a) (ha' : a < π) (hb : 0 < b) (hb' : b < π)
    (hpa : 2*p*Real.cos a = 1+p^2-q^2) (hc : p*Real.cos a+q*Real.cos b = 1)
    (hv : p*Real.sin a = v) (hw : q*Real.sin b = v) :
    (q:ℂ)*cf p q 0 1 = (v01 p q a b v : ℂ) ∧ (p:ℂ)*q*cf p q 1 1 = (v11 p q a b v : ℂ) := by
  have br := branchRule p q a hp hq ha ha' hpa
  have hu : Continuous (innerW p q) := by unfold innerW E; fun_prop
  have ht : Continuous (fun t : ℝ => -E (-t)) := by unfold E; fun_prop
  have ho : Continuous (outerW p q) := by
    unfold outerW
    apply continuous_const.div (by unfold E; fun_prop)
    intro t
    exact fun h => (rightHP p t hp hp').ne' (by rw [h];rfl)
  have i0 := threePieces (mixW p q) (innerW p q) (outerW p q) (U0 p q) (V0 p q) a ha ha' hu ho
    (fun t => derivU0 p q t hp hp' hq) (fun t => derivV0 p q t hp hp' hq)
    (fun t h => (br t).1 h) (fun t h h' => (br t).2 h h')
  have i1 := threePieces (fun t => -E (-t)*mixW p q t) (fun t => -E (-t)*innerW p q t)
    (fun t => -E (-t)*outerW p q t) (U1 p q) (V1 p q) a ha ha' (ht.mul hu) (ht.mul ho)
    (fun t => derivU1 p q t hp hp' hq) (fun t => derivV1 p q t hp hp' hq)
    (fun t h => by rw [(br t).1 h]) (fun t h h' => by rw [(br t).2 h h'])
  obtain ⟨la,lb⟩ := arcLog p q a b hq hb hb' hc (hv.trans hw.symm)
  have ep : E π = -1 := by rw [E, mul_comm Complex.I, Complex.exp_pi_mul_I]
  have em : E (-π) = -1 := by rw [E_neg,ep];norm_num
  have he : E (-a) = E a - 2*(Real.sin a:ℂ)*Complex.I := by
    have h (t : ℝ) : E t = (Real.cos t : ℂ) + Real.sin t * Complex.I := by
      rw [E, mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [h,h,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
    ring
  have hp0 : (p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hq0 : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  constructor
  · rw [(slice p q hq).1, i0]
    unfold v01 U0 V0
    simp only [neg_neg,la,lb,ep,em]
    rw [he, ← hv]
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  · rw [(slice p q hq).2, i1]
    unfold v11 U1 V1
    simp only [neg_neg,la,lb,ep,em]
    rw [he, ← hv]
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring


private lemma swapCoef (p q : ℝ) : cf p q 1 0 = cf q p 0 1 := by
  unfold cf boxU
  rw [Measure.volume_eq_prod, ← setIntegral_prod_swap (μ := volume) (ν := volume)
    (Icc (0:ℝ) 1) (Icc (0:ℝ) 1)
    (fun x : ℝ × ℝ => P q p x * E (-2*Real.pi*(((0:ℤ):ℝ)*x.1+((1:ℤ):ℝ)*x.2)))]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have he : Q q p x.swap = Q p q x := by
    change 1+(q:ℂ)*E (2*Real.pi*x.2)+(p:ℂ)*E (2*Real.pi*x.1) =
      1+(p:ℂ)*E (2*Real.pi*x.1)+(q:ℂ)*E (2*Real.pi*x.2)
    ring
  simp only [P, he, Prod.fst_swap, Prod.snd_swap, Int.cast_zero, Int.cast_one,
    zero_mul, one_mul, add_zero, zero_add]

private lemma am91b_linear (A B : ℂ) :
    (∫ x in Icc (0:ℝ) 1, A + B * E (2*Real.pi*x)) = A := by
  have he : (∫ x in Icc (0:ℝ) 1, E (2*Real.pi*x)) = 0 := by
    rw [am91b_avg E]
    exact Harm91.av_mean (fun z => z) (fun _ _ => differentiableAt_id)
  have hB : Continuous (fun x : ℝ => B * E (2*Real.pi*x)) := by
    unfold E
    fun_prop
  have hA : Continuous (fun _ : ℝ => A) := continuous_const
  rw [integral_add hA.integrableOn_Icc hB.integrableOn_Icc,
    integral_const_mul, he, mul_zero, add_zero, setIntegral_const,
    Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul]

private lemma am91b_Q (p q : ℝ) : (∫ x in boxU, Q p q x) = 1 := by
  have hc : Continuous (Q p q) := by unfold Q E; fun_prop
  have hi : IntegrableOn (Q p q) boxU :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  unfold boxU
  rw [Measure.volume_eq_prod, setIntegral_prod (μ := volume) (ν := volume)
    (s := Icc (0:ℝ) 1) (t := Icc (0:ℝ) 1) (Q p q) hi]
  have hy (x : ℝ) : (∫ y in Icc (0:ℝ) 1, Q p q (x,y)) =
      1+(p:ℂ)*E (2*Real.pi*x) :=
    am91b_linear (1+(p:ℂ)*E (2*Real.pi*x)) q
  simp_rw [hy]
  exact am91b_linear 1 p

private lemma coeffUnit (p q : ℝ) :
    cf p q 0 0 + (p:ℂ)*cf p q 1 0 + (q:ℂ)*cf p q 0 1 = 1 := by
  let R := fun (j k : ℤ) (x : ℝ × ℝ) =>
    P p q x * E (-2*Real.pi*((j:ℝ)*x.1+(k:ℝ)*x.2))
  have hR (j k : ℤ) : Integrable (R j k) (volume.restrict boxU) :=
    phaseWeight p q j k
  have h0 := hR 0 0
  have hx := (hR 1 0).const_mul (p:ℂ)
  have hy := (hR 0 1).const_mul (q:ℂ)
  have h01 : Integrable (fun x => R 0 0 x + (p:ℂ) * R 1 0 x)
      (volume.restrict boxU) := h0.add hx
  change (∫ x in boxU, R 0 0 x) + (p:ℂ)*(∫ x in boxU, R 1 0 x) +
    (q:ℂ)*(∫ x in boxU, R 0 1 x) = 1
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h0 hx,
    ← integral_add h01 hy, ← am91b_Q p q]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have he (t : ℝ) : E (-2*Real.pi*t) = conj (E (2*Real.pi*t)) := by
    rw [show -2*Real.pi*t = -(2*Real.pi*t) by ring, E_neg, E_conj]
  have hz : P p q x * star (Q p q x) = Q p q x := by
    unfold P
    by_cases h : Q p q x = 0
    · simp [h]
    · exact div_mul_cancel₀ _ (star_ne_zero.mpr h)
  calc
    _ = P p q x * star (Q p q x) := by
      simp only [R, Int.cast_zero, Int.cast_one, zero_mul, one_mul, add_zero,
        zero_add, mul_zero, show E 0 = 1 by simp [E], he]
      simp only [Complex.star_def, Q, map_add, map_one, map_mul, Complex.conj_ofReal]
      ring
    _ = _ := hz



private lemma result805 :
    (cf aa bb 0 0 * cf aa bb 1 1 - cf aa bb 1 0 * cf aa bb 0 1).re < -(1/5:ℝ) := by
  obtain ⟨hp,hp1,hq,hq1,ha,ha1,hb,hb1,hpa,hqb,hv,hw,hp2,hq2⟩ := nums
  obtain ⟨hc,hd⟩ := cfExact aa bb al be vv hp hp1 hq ha ha1 hb hb1
    (by linarith) (by linarith) hv hw
  have he := (cfExact bb aa be al vv hq hq1 hp hb hb1 ha ha1
    (by linarith) (by linarith) hw hv).1
  rw [← swapCoef aa bb] at he
  have hf := coeffUnit aa bb
  rw [he,hc] at hf
  have h0 : cf aa bb 0 0 = 1 - (v01 aa bb al be vv:ℂ) - (v01 bb aa be al vv:ℂ) := by
    linear_combination hf
  have hs : (((aa*bb:ℝ):ℂ)*(cf aa bb 0 0*cf aa bb 1 1-cf aa bb 1 0*cf aa bb 0 1)) =
      (((1 - v01 aa bb al be vv - v01 bb aa be al vv) * v11 aa bb al be vv -
        v01 aa bb al be vv * v01 bb aa be al vv : ℝ) : ℂ) := by
    push_cast
    rw [h0,← hd,← hc,← he]
    ring
  apply (mul_lt_mul_iff_right₀ (mul_pos hp hq)).mp
  have hr (z : ℂ) : (((aa*bb:ℝ):ℂ)*z).re = aa*bb*z.re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← hr, hs, Complex.ofReal_re, mul_comm (aa*bb)]
  simpa only [mul_assoc] using numeric


theorem Conjectures.TriangleLogSaving.Am91b : (open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

let D := (Set.Icc (0:ℝ) 1) ×ˢ (Set.Icc (0:ℝ) 1)
let f := fun x : ℝ × ℝ => 1 + e (2*Real.pi*x.1)/(Real.sqrt 2:ℂ)
 + e (2*Real.pi*x.2)/(Real.sqrt 3:ℂ)
let C := fun j k : ℤ => ∫ x in D, f x / star (f x) *
 e (-2*Real.pi*((j:ℝ)*x.1+(k:ℝ)*x.2))
IntegrableOn (fun x => f x / star (f x)) D ∧
 (C 0 0*C 1 1-C 1 0*C 0 1).re < -(1/5:ℝ)) := by
  intro e D f C
  have hf : f = Q aa bb := by
    funext x
    simp only [f,e,Q,aa,bb,E,Complex.ofReal_inv,div_eq_mul_inv]
    ring
  have hc : C = cf aa bb := by
    unfold C
    rw [hf]
    rfl
  rw [hc, hf]
  exact ⟨phaseInt aa bb, result805⟩
