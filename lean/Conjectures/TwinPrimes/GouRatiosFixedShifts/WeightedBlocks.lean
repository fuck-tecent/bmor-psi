import Conjectures.TwinPrimes.GouRatiosFixedShifts.ShiftedPair
import Conjectures.TwinPrimes.GouRatiosFixedShifts.SwapIntegral

open scoped Topology SchwartzMap Interval
open Complex Real Set MeasureTheory Filter
namespace GouFixed
noncomputable section

private lemma shell_primitive {K d : ℝ} (hK : 0≤K) (hd : 0<d) :
    ∃ C : ℝ, 0≤C ∧ ∀ {L : ℝ}, 8≤L → ∀ F : ℝ → ℂ, F L=0 →
    (∀ a b:ℝ, L≤a → a≤b → b≤3*a/2 → ‖F b-F a‖≤K*b^d) →
    ∀ t, L≤t → ‖F t‖ ≤ C*t^d := by
  let q : ℝ := (3/2:ℝ)^d
  have hq : 1<q := Real.one_lt_rpow (by norm_num) hd
  let C := K*q/(q-1)
  have hC : 0≤C := div_nonneg (mul_nonneg hK (zero_le_one.trans hq.le)) (sub_nonneg.mpr hq.le)
  have hC1 : C*(q-1) = K*q := div_mul_cancel₀ _ (sub_ne_zero.mpr hq.ne')
  have hKC : K ≤ C := by nlinarith [mul_nonneg hK (by linarith : 0≤q-1)]
  refine ⟨C,hC,?_⟩
  intro L hL F hFL hlocal t ht
  generalize hn : ⌊t⌋₊ = n
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    by_cases hnear : t≤3*L/2
    · have h := hlocal L t le_rfl ht hnear
      rw [hFL,sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_right hKC (Real.rpow_nonneg (by linarith) _))
    let u := t/(3/2)
    have hu : L≤u := by dsimp [u]; linarith
    have hut : u≤t := by dsimp [u]; linarith
    have htu : t = 3/2*u := by dsimp [u]; ring
    have hf : ⌊u⌋₊<n := by
      have hh := Nat.floor_mono (by dsimp [u]; linarith : u+1≤t)
      rwa [Nat.floor_add_one (by linarith : 0≤u),hn] at hh
    have hu' := ih _ hf u hu rfl
    have hloc := hlocal u t hu hut (by linarith only [htu])
    calc ‖F t‖ ≤ ‖F t-F u‖+‖F u‖ := by simpa using norm_add_le (F t-F u) (F u)
         _ ≤ K*t^d+C*u^d := add_le_add hloc hu'
         _ = C*t^d := by
           rw [htu, Real.mul_rpow (by norm_num : (0:ℝ)≤3/2) (by linarith)]
           dsimp only [q] at hC1
           linear_combination -(u^d)*hC1

private lemma rpow_le_sq_add {d x : ℝ} (hx : 0≤x) (hd : 0≤d) (hd2 : d≤2) : x^d ≤ 1+x^2 := by
  rcases le_or_gt 1 x with h|h
  · have h' := Real.rpow_le_rpow_of_exponent_le h hd2
    rw [Real.rpow_two] at h'
    linarith
  · have := Real.rpow_le_one hx h.le hd
    nlinarith [sq_nonneg x]

theorem weighted_primitive_bound (g : 𝓢(ℝ,ℂ)) {d : ℝ} (hd : 0≤d) (hd2 : d≤2) :
    ∃ C:ℝ, 0<C ∧ ∀ {a b K : ℝ}, 0≤a → a≤b → 0≤K → ∀ F : ℝ → ℂ,
    Continuous F → (∀ r∈Icc a b, ‖∫ t in a..r,F t‖ ≤ K*r^d) →
    ‖∫ t in a..b,g t*F t‖ ≤ C*K := by
  let g' := SchwartzMap.derivCLM ℝ ℂ g
  let w (t:ℝ) := (1+t^2)*‖g' t‖
  have hi : Integrable w := by
    have h := g'.integrable.norm.add (g'.integrable_pow_mul volume 2)
    convert h using 1
    ext t
    simp [w,add_mul,Real.norm_eq_abs]
  let P := SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ 2 0 g
  have hP : 0≤P := add_nonneg (apply_nonneg ..) (apply_nonneg ..)
  let C := P+(∫ t,w t)+1
  have hW (t : ℝ) : 0≤w t := by dsimp [w]; positivity
  have hC : 0<C := by dsimp [C]; linarith [integral_nonneg (μ:=volume) hW]
  refine ⟨C,hC,?_⟩
  intro a b K ha hab hK F hF hprim
  let V (r:ℝ) := ∫ t in a..r,F t
  have hV (r:ℝ) : HasDerivAt V (F r) r :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable a r)
      (hF.stronglyMeasurableAtFilter volume (𝓝 r)) hF.continuousAt
  have hcV : Continuous V := continuous_iff_continuousAt.mpr fun r => (hV r).continuousAt
  have hgt (r:ℝ) : HasDerivAt (g:ℝ→ℂ) (g' r) r := g.hasDerivAt r
  have hIB := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u:=(g:ℝ→ℂ)) (v:=V)
    (a:=a) (b:=b) (fun t _ => hgt t) (fun t _ => hV t)
    (g'.continuous.intervalIntegrable a b) (hF.intervalIntegrable a b)
  rw [show V a=0 by simp [V],mul_zero,sub_zero] at hIB
  have hleft : ‖g b * V b‖ ≤ K*P := by
    have h1 := g.norm_le_seminorm ℝ b
    have h2 := g.norm_pow_mul_le_seminorm ℝ 2 b
    rw [Real.norm_eq_abs,sq_abs] at h2
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (hprim b ⟨hab,le_rfl⟩) (norm_nonneg _)).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (rpow_le_sq_add (ha.trans hab) hd hd2) (norm_nonneg (g b))).trans
      (by dsimp [P]; nlinarith only [h1,h2] : (1+b^2)*‖g b‖≤P)) hK]
  have hright : ‖∫ t in a..b, g' t * V t‖ ≤ K*(∫ t,w t) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    have hwi := hi.const_mul K
    have hI := intervalIntegral.integral_mono_on (μ:=volume) hab
      ((g'.continuous.mul hcV).norm.intervalIntegrable a b) (hwi.intervalIntegrable) (fun t ht => ?_)
    · refine hI.trans ?_
      rw [intervalIntegral.integral_of_le hab, ← integral_const_mul]
      exact setIntegral_le_integral hwi (.of_forall fun t => mul_nonneg hK (hW t))
    · change ‖g' t * V t‖ ≤ K*w t
      rw [norm_mul]
      have hVb := (hprim t ht).trans (mul_le_mul_of_nonneg_left
        (rpow_le_sq_add (ha.trans ht.1) hd hd2) hK)
      calc _ ≤ ‖g' t‖*(K*(1+t^2)) := mul_le_mul_of_nonneg_left hVb (norm_nonneg _)
           _ = K*w t := by dsimp [w]; ring
  rw [hIB]
  refine (norm_sub_le ..).trans ((add_le_add hleft hright).trans ?_)
  dsimp [C]
  linarith

def pairError (η u v t : ℝ) : ℂ :=
  let d : ℂ := (1/2+η:ℝ)
  let z : ℂ := (2*η:ℝ)+((u+v:ℝ):ℂ)*I
  GouLegendre.Zl (d+((t+u:ℝ):ℂ)*I)*GouLegendre.Zl (d+((v-t:ℝ):ℂ)*I) -
    (GouLegendre.Pfun z + GouLegendre.Cfun z*((t/(2*Real.pi):ℝ):ℂ)^(-z))

private lemma pairError_cont {η : ℝ} (hη : 0<η) (hη' : η≤1/50)
    (hRH : RiemannHypothesis) (u v : ℝ) {t:ℝ} (ht : 0<t) :
    ContinuousAt (pairError η u v) t := by
  let z : ℂ := (2*η:ℝ)+((u+v:ℝ):ℂ)*I
  have hd := GouLegendre.Zl_line_continuous hRH (by linarith : 1/2<1/2+η) (by linarith : 1/2+η<1)
  have hw := (Complex.continuousAt_ofReal_cpow_const (t/(2*Real.pi)) (-z)
    (.inr (div_pos ht (by positivity)).ne')).comp (f:=fun y:ℝ => y/(2*Real.pi)) (continuousAt_id.div_const _)
  exact ((hd.continuousAt.comp (f:=fun y:ℝ => y+u) (by fun_prop)).mul
    (hd.continuousAt.comp (f:=fun y:ℝ => v-y) (by fun_prop))).sub
      (continuousAt_const.add (continuousAt_const.mul hw))

theorem pairError_local {ω η ε : ℝ} (hω : ω≤1/2) (hRC : GouLegendre.RC ω) (hRH : RiemannHypothesis)
    (hη : 0<η) (hη' : η≤1/50) (hε : 0<ε) :
    ∃ K Q:ℝ, 0≤K ∧ 8≤Q ∧ ∀ a b u v : ℝ,
    Q≤a → a≤b → b≤3*a/2 → |u|+|v|≤Real.sqrt (a/2) →
    ‖∫ t in a..b, pairError η u v t‖ ≤ K*b^(1-ω+ε) := by
  obtain ⟨K,Q,hK,hQ,H⟩ := pair_translate hω hRC hRH hη hη' hε
  refine ⟨K,Q,hK.le,hQ,?_⟩
  intro a b u v ha hab hba huv
  let d : ℂ := (1/2+η:ℝ)
  let z : ℂ := (2*η:ℝ)+((u+v:ℝ):ℂ)*I
  let f (t:ℝ) := GouLegendre.Zl (d+((t+u:ℝ):ℂ)*I)*GouLegendre.Zl (d+((v-t:ℝ):ℂ)*I)
  let w (t:ℝ) := ((t/(2*Real.pi):ℝ):ℂ)^(-z)
  have hd := GouLegendre.Zl_line_continuous hRH (by linarith : 1/2<1/2+η) (by linarith : 1/2+η<1)
  have hf : Continuous f := (hd.comp (f:=fun t:ℝ=>t+u) (by fun_prop)).mul (hd.comp (f:=fun t:ℝ=>v-t) (by fun_prop))
  have hw : ContinuousOn w [[a,b]] := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht0 : 0<t/(2*Real.pi) := div_pos (by linarith [ht.1]) (by positivity)
    exact ((Complex.continuousAt_ofReal_cpow_const _ (-z) (.inr ht0.ne')).comp
      (f:=fun x:ℝ => x/(2*Real.pi)) (continuousAt_id.div_const _)).continuousWithinAt
  change ‖∫ t in a..b, f t - (GouLegendre.Pfun z + GouLegendre.Cfun z*w t)‖ ≤ _
  have hcw : IntervalIntegrable (fun t=> GouLegendre.Cfun z*w t) volume a b :=
    hw.intervalIntegrable.const_mul _
  have hp : IntervalIntegrable (fun _ : ℝ => GouLegendre.Pfun z) volume a b := intervalIntegrable_const
  have hadd : IntervalIntegrable (fun t=>GouLegendre.Pfun z + GouLegendre.Cfun z*w t) volume a b := hp.add hcw
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) hadd,
    intervalIntegral.integral_add hp hcw,intervalIntegral.integral_const,intervalIntegral.integral_const_mul,Complex.real_smul]
  exact H a b u v ha hab hba huv

theorem high_time_estimate {ω η ε : ℝ} (hω : 0<ω) (hω' : ω≤1/2) (hRC : GouLegendre.RC ω)
    (hRH : RiemannHypothesis) (hη : 0<η) (hη' : η≤1/50) (hε : 0<ε) (hε' : ε≤1)
    (g : 𝓢(ℝ,ℂ)) :
    ∃ K Q:ℝ, 0<K ∧ 8≤Q ∧ ∀ T a b u v:ℝ, 0<T → Q≤T*a → a≤b →
      |u|+|v|≤Real.sqrt (T*a/2) →
      ‖∫ r in a..b, g r * pairError η u v (T*r)‖ ≤ K*T^(-ω+ε) := by
  let d := 1-ω+ε
  have hd : 0<d := by dsimp [d]; linarith
  have hd' : d≤2 := by dsimp [d]; linarith
  obtain ⟨K,Q,hK,hQ,H⟩ := pairError_local hω' hRC hRH hη hη' hε
  obtain ⟨C,hC,Hsum⟩ := shell_primitive hK hd
  obtain ⟨B,hB,Hweight⟩ := weighted_primitive_bound g hd.le hd'
  refine ⟨B*C+1,Q,by positivity,hQ,?_⟩
  intro T a b u v hT hL hab huv
  let L := T*a
  have hL8 := hQ.trans hL
  have hL0 : 0<L := lt_of_lt_of_le (by norm_num : (0:ℝ)<8) hL8
  have ha : 0≤a := nonneg_of_mul_nonneg_right hL0.le hT
  let f (x:ℝ) := pairError η u v (max x L)
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr; intro x
    exact (pairError_cont hη hη' hRH u v (hL0.trans_le (le_max_right _ _))).comp
      (f:=fun r:ℝ => max r L) (by fun_prop)
  let J (x:ℝ) := ∫ t in L..x, f t
  have hJ (x:ℝ) (hx:L≤x) : ‖J x‖≤C*x^d := by
    apply Hsum (L:=L) hL8 J (by simp [J]) _ x hx
    intro p q hp hpq hq
    rw [show J q - J p = ∫ t in p..q,f t from intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
    have he := intervalIntegral.integral_congr (μ:=volume) (f:=f) (g:=pairError η u v) (a:=p) (b:=q) (fun y hy => by
      rw [uIcc_of_le hpq] at hy; dsimp [f]; rw [max_eq_left (hp.trans hy.1)])
    rw [he]
    exact H p q u v (hL.trans hp) hpq hq (huv.trans (Real.sqrt_le_sqrt (by dsimp [L] at hp; linarith)))
  have hg (r:ℝ) (hr:r∈Icc a b) : ‖∫ t in a..r, f (T*t)‖ ≤
      (C*T^(-ω+ε))*r^d := by
    rw [intervalIntegral.integral_comp_mul_left f hT.ne', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
    have hh := hJ (T*r) (mul_le_mul_of_nonneg_left hr.1 hT.le)
    refine (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hT.le)).trans_eq ?_
    rw [Real.mul_rpow hT.le (ha.trans hr.1),show -ω+ε = (-1:ℝ)+d by dsimp [d]; ring,
      Real.rpow_add hT (-1) d,Real.rpow_neg_one]
    ring
  have he := Hweight ha hab (mul_nonneg hC (Real.rpow_nonneg hT.le _)) (fun r => f (T*r))
    (hf.comp (by fun_prop)) hg
  have hEq : (∫ r in a..b, g r * f (T*r)) = ∫ r in a..b, g r*pairError η u v (T*r) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hab] at hr
    change g r * pairError η u v (max (T*r) L) = _
    rw [max_eq_left (mul_le_mul_of_nonneg_left hr.1 hT.le)]
  rw [hEq] at he
  exact he.trans (by nlinarith only [Real.rpow_pos_of_pos hT (-ω+ε)])

theorem pairError_crude {η : ℝ} (hη : 0<η) (hη' : η≤1/50) (hRH : RiemannHypothesis) :
    ∃ K:ℝ, 0<K ∧ ∀ u v t : ℝ, 0<t →
      ‖pairError η u v t‖ ≤ K*(1+|u|+|v|+t)^2*(1+t⁻¹) := by
  obtain ⟨B,hB,hZ⟩ := GouLegendre.Zl_line_bound hRH (by linarith : 1/2<1/2+η) (by linarith : 1/2+η<1) one_pos
  obtain ⟨C,hC,hPC⟩ := GouLegendre.PC_line_bound hRH (by linarith : 0<2*η) (by linarith : 2*η≤1/8) one_pos
  refine ⟨B^2+C+2*Real.pi*C,by positivity,fun u v t ht=>?_⟩
  let S := 1+|u|+|v|+t
  have hS : 1≤S := by dsimp [S]; linarith [abs_nonneg u,abs_nonneg v]
  have hS0 := zero_le_one.trans hS
  have hS2 := (le_mul_of_one_le_right hS0 hS : S≤S*S)
  let z : ℂ := (2*η:ℝ)+((u+v:ℝ):ℂ)*I
  let d : ℂ := (1/2+η:ℝ)
  let w := ((t/(2*Real.pi):ℝ):ℂ)^(-z)
  have hL1 : ‖GouLegendre.Zl (d+((t+u:ℝ):ℂ)*I)‖ ≤ B*S := by
    have H := hZ (t+u); rw [Real.rpow_one] at H
    exact H.trans (mul_le_mul_of_nonneg_left (by dsimp [S]; linarith [abs_add_le t u,abs_of_pos ht,abs_nonneg v]) hB.le)
  have hL2 : ‖GouLegendre.Zl (d+((v-t:ℝ):ℂ)*I)‖ ≤ B*S := by
    have H := hZ (v-t); rw [Real.rpow_one] at H
    exact H.trans (mul_le_mul_of_nonneg_left (by dsimp [S]; linarith [abs_sub v t,abs_of_pos ht,abs_nonneg u]) hB.le)
  have H := hPC (u+v)
  rw [Real.rpow_one] at H
  have hcS : C*(1+|u+v|)≤C*S := mul_le_mul_of_nonneg_left (by dsimp [S]; linarith [abs_add_le u v]) hC.le
  have hw : ‖w‖ ≤ (2*Real.pi)*(1+t⁻¹) := by
    have hp : 0<2*Real.pi := by positivity
    have hb : 1≤2*Real.pi := by linarith [Real.pi_gt_three]
    have hl : z.re=2*η := by simp [z]
    dsimp [w]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (div_pos ht hp),Complex.neg_re,hl,
      Real.div_rpow ht.le hp.le, Real.rpow_neg hp.le, div_inv_eq_mul]
    have hpi : (2*Real.pi)^(2*η) ≤ 2*Real.pi :=
      (Real.rpow_le_rpow_of_exponent_le hb (by linarith : 2*η≤1)).trans_eq (Real.rpow_one _)
    have htp : t^(-(2*η)) ≤ 1+t⁻¹ := by
      by_cases h : 1≤t
      · exact (Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)).trans (by linarith [inv_pos.mpr ht])
      · have H := Real.rpow_le_rpow_of_exponent_ge ht (le_of_not_ge h) (by linarith : (-1:ℝ)≤ -(2*η))
        rw [Real.rpow_neg_one] at H
        linarith
    exact (mul_le_mul htp hpi (Real.rpow_nonneg hp.le _) (by positivity)).trans_eq (mul_comm ..)
  have hg : 1≤1+t⁻¹ := by linarith [inv_pos.mpr ht]
  unfold pairError
  refine (norm_sub_le ..).trans ((add_le_add (le_of_eq (norm_mul ..)) (norm_add_le ..)).trans ?_)
  rw [norm_mul]
  have hG := mul_le_mul hL1 hL2 (norm_nonneg _) (mul_nonneg hB.le hS0)
  have hJ := (mul_le_mul (H.2.trans hcS) hw (norm_nonneg _) (mul_nonneg hC.le hS0))
  have hP := H.1.trans hcS
  change _ + (‖GouLegendre.Pfun z‖ + ‖GouLegendre.Cfun z‖ * ‖w‖) ≤ _*S^2*_
  refine (add_le_add hG (add_le_add hP hJ)).trans ?_
  have hss : S ≤ S^2 := by nlinarith only [hS2]
  have hb := le_mul_of_one_le_right (by positivity : 0≤B^2*S^2) hg
  have hc := le_mul_of_one_le_right (by positivity : 0≤C*S^2) hg
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hss (mul_nonneg (by positivity : 0≤2*Real.pi) hC.le)) (zero_le_one.trans hg)
  nlinarith only [hb,hc,hmul,mul_le_mul_of_nonneg_left hss hC.le]

theorem weighted_full_error {ω η ε : ℝ} (hω : 0<ω) (hω' : ω≤1/2)
    (hRC : GouLegendre.RC ω) (hRH : RiemannHypothesis) (hη : 0<η) (hη' : η≤1/50)
    (hε : 0<ε) (hε' : ε≤1) (h m:ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ T u v : ℝ, 1≤T →
      ‖∫ r in Ioi (0:ℝ), Detector.weight h (m+1) r * pairError η u v (T*r)‖ ≤
        C*(T^(-ω+ε)+(1+|u|+|v|)^(2*(m+2)+4)/T^(m+2)) := by
  let g := Detector.weightSch h (m+1)
  obtain ⟨K,Q,hK,hQ,hhigh⟩ := high_time_estimate hω hω' hRC hRH hη hη' hε hε' g
  obtain ⟨B,hB,hcr⟩ := pairError_crude hη hη' hRH
  obtain ⟨D,hD,hg⟩ := Detector.timePacket_small h (m+1)
  let C₁ := 4*D*B*(1+Q+2)^2*(Q+2)^(m+2)
  have hC₁ : 0<C₁ := by dsimp [C₁]; positivity
  refine ⟨K+C₁,by positivity,fun T u v hT=>?_⟩
  have ht := zero_lt_one.trans_le hT
  let V := 1+|u|+|v|
  have hv : 1≤V := by dsimp [V]; linarith [abs_nonneg u,abs_nonneg v]
  have hv0 := zero_le_one.trans hv
  let L := (Q+2)*V^2
  have hLQ : Q≤L := by
    have h := one_le_pow₀ hv (n:=2)
    dsimp [L]; nlinarith [mul_nonneg (by linarith : 0≤Q+2) (sub_nonneg.mpr h)]
  have hL1 : 1≤L := by linarith
  let a := L/T
  have ha : 0<a := div_pos (zero_lt_one.trans_le hL1) ht
  have hTa : T*a=L := by dsimp [a]; field_simp
  have huv : |u|+|v|≤Real.sqrt (T*a/2) := by
    rw [hTa]; apply Real.le_sqrt_of_sq_le
    have h := mul_le_mul_of_nonneg_right (show 2≤Q+2 by linarith) (sq_nonneg V)
    dsimp only [L,V] at *
    nlinarith [abs_nonneg u, abs_nonneg v]
  let f (r:ℝ) := g r*pairError η u v (T*r)
  have hbound (r:ℝ) (hr:r∈Ioc 0 a) : ‖f r‖ ≤ (4*D*B)*((1+Q+2)*V^2)^2 * a^(m+1) := by
    have hr0 : 0<r := hr.1
    have htr : 0<T*r := mul_pos ht hr0
    have htrL : T*r≤L := hTa ▸ mul_le_mul_of_nonneg_left hr.2 ht.le
    have hg0 : ‖g r‖ ≤ 2*D*r^(m+1) := by
      change ‖Detector.timePacket h (m+1) r + Detector.timePacket h (m+1) (-r)‖ ≤ _
      have hh := add_le_add (hg r) (hg (-r))
      rw [abs_neg,abs_of_pos hr.1] at hh
      refine (norm_add_le ..).trans (hh.trans_eq (by ring))
    have hV : V+T*r ≤ (1+Q+2)*V^2 := by
      have h := le_mul_of_one_le_right hv0 hv
      dsimp [L] at htrL; nlinarith
    have hl : r^(m+1)*(1+(T*r)⁻¹) ≤ 2*a^(m+1) := by
      have hTinv : 1 ≤ T*a := hTa ▸ hL1
      have hpow := pow_le_pow_left₀ hr.1.le hr.2 m
      have hpow' := pow_le_pow_left₀ hr.1.le hr.2 (m+1)
      have he : r^(m+1)*(T*r)⁻¹ = r^m/T := by rw [pow_succ]; field_simp [hr0.ne',ht.ne']
      rw [mul_add,mul_one,he]
      have hb' : r^m/T ≤ a^(m+1) := by
        rw [div_le_iff₀ ht,pow_succ]
        nlinarith only [hpow,mul_le_mul_of_nonneg_left hTinv (pow_nonneg ha.le m)]
      linarith
    have hsq := pow_le_pow_left₀ (add_nonneg hv0 htr.le) hV 2
    calc ‖f r‖ = ‖g r‖*‖pairError η u v (T*r)‖ := norm_mul .. 
         _ ≤ (2*D*r^(m+1))*(B*(V+T*r)^2*(1+(T*r)⁻¹)) :=
              mul_le_mul hg0 (hcr u v (T*r) htr) (norm_nonneg _) (by positivity)
         _ ≤ (2*D*B)*(((1+Q+2)*V^2)^2)*(r^(m+1)*(1+(T*r)⁻¹)) := by
              nlinarith only [mul_le_mul_of_nonneg_left hsq
                (by positivity : 0≤2*D*B*(r^(m+1)*(1+(T*r)⁻¹)))]
         _ ≤ _ := by
              nlinarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0≤2*D*B*((1+Q+2)*V^2)^2)]
  have hlow := intervalIntegral.norm_integral_le_of_norm_le_const (f:=f)
    (a:=0) (b:=a) (fun r hr => hbound r (by simpa [uIoc_of_le ha.le] using hr))
  rw [sub_zero,abs_of_pos ha] at hlow
  have hcost : (4*D*B)*((1+Q+2)*V^2)^2 * a^(m+1)*a =
      C₁*V^(2*(m+2)+4)/T^(m+2) := by
    rw [pow_add V (2*(m+2)) 4,pow_mul]
    dsimp [C₁,a,L]
    simp only [mul_pow,div_pow]
    field_simp
    ring
  have hsmall := hlow.trans_eq hcost
  change ‖∫ r in Ioi (0:ℝ), f r‖ ≤ _
  by_cases hi : IntegrableOn f (Ioi (0:ℝ))
  · have hI : IntervalIntegrable f volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr (hi.mono_set fun _ h => h.1)
    have heq := intervalIntegral.integral_interval_add_Ioi' hI (hi.mono_set (Ioi_subset_Ioi ha.le))
    have hh : ‖∫ r in Ioi a, f r‖ ≤ K*T^(-ω+ε) := by
      apply le_of_tendsto (intervalIntegral_tendsto_integral_Ioi a (hi.mono_set (Ioi_subset_Ioi ha.le)) tendsto_id).norm
      filter_upwards [eventually_ge_atTop a] with b hb
      exact hhigh T a b u v ht (hTa.symm ▸ hLQ) hb huv
    rw [← heq]
    refine (norm_add_le ..).trans ((add_le_add hsmall hh).trans ?_)
    change _ ≤ (K+C₁)*(T^(-ω+ε)+V^_/T^_)
    rw [mul_div_assoc, mul_add (K+C₁), add_comm (C₁*_) (K*_)]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁.le) (Real.rpow_nonneg ht.le _)
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) (div_nonneg (pow_nonneg hv0 _) (pow_nonneg ht.le _))
  · rw [integral_undef hi,norm_zero]
    positivity

end
end GouFixed
