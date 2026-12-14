import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart093

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: CorrelationPayment

namespace Wu2008DoubleSieve.CorrelationPayment

open Real

noncomputable section

def CountBound (L : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (L*wuSingularSeries N*N/log N^(2 : ℕ) ≤
        ((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ)) ∧
      (L*wuSingularSeries N*N/log N^(2 : ℕ) ≤
        ((Finset.filter (fun p => Nat.Prime p ∧ 0 < N-p ∧
          ArithmeticFunction.cardFactors (N-p) ≤ 2) (Finset.range (N+1))).card : ℝ))

theorem pay {L : ℝ} (hL : L < JointHMotherPayment.unroundedCoefficient) :
    CountBound L := by
  have h := JointHMotherPayment.unrounded_ordinary_P2_same_threshold
    (JointHMotherPayment.unroundedCoefficient-L) (sub_pos.mpr hL)
  simpa only [CountBound, sub_sub_cancel] using h

end

end Wu2008DoubleSieve.CorrelationPayment

end

section

-- Source: SharedRationalEnvelope

namespace Wu2008DoubleSieve.SharedRationalEnvelope

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open FixedCoefficientUpperEnclosure (a s)

open FixedCoefficientHLowerEnclosure (c)

open Phase22 (u pull)

open scoped Interval

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

noncomputable section

theorem density_upper {v : ℝ} (hv : 2 ≤ v) (hv3 : v ≤ 3) :
    wuLowerCoefficient v/v ≤ (v-2)/(2*(v-1)) := by
  have hv0 : 0 < v := by linarith
  have hv1 : v-1 ≠ 0 := by linarith
  have h := VariableUpperEnvelope.log_chord_upper (z := v-2) (by linarith)
  have he0 : wuLowerCoefficient v = log (v-1) :=
    jr1965f_normalized_firstInterval hv (by linarith)
  rw [he0]
  have he : 1+(v-2) = v-1 := by ring
  rw [he] at h
  apply (div_le_iff₀ hv0).2
  convert h using 1
  field_simp [hv1]
  ring

theorem upper_log {v : ℝ} (hv : 3 ≤ v) (hv4 : v ≤ 4) :
    wuUpperCoefficient v ≤ 1+(v-3-log (v-2))/2 := by
  have hr := wuUpperCoefficient_sub_eq_integral (by norm_num : (2 : ℝ) ≤ 3) hv
  have he : wuUpperCoefficient 3 = 1 := jr1965F_normalized_initial (by norm_num) le_rfl
  have hab : 2 ≤ v-1 := by linarith
  have hi : IntervalIntegrable (fun x : ℝ => (x-2)/(2*(x-1))) volume 2 (v-1) := by
    apply ContinuousOn.intervalIntegrable
    refine (continuousOn_id.sub continuousOn_const).div
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)) ?_
    intro x hx
    rw [uIcc_of_le hab] at hx
    have : 0 < 2*(x-1) := by linarith [hx.1]
    exact this.ne'
  have hm := intervalIntegral.integral_mono_on hab
    (wuLowerCoefficient_div_intervalIntegrable (by norm_num) hab) hi
    (fun x hx => density_upper hx.1 (by linarith [hx.2]))
  have hd (x : ℝ) (hx : x ∈ uIcc 2 (v-1)) :
      HasDerivAt (fun x : ℝ => (x-2-log (x-1))/2) ((x-2)/(2*(x-1))) x := by
    rw [uIcc_of_le hab] at hx
    have hn : x-1 ≠ 0 := by linarith [hx.1]
    convert (((hasDerivAt_id x).sub_const 2).sub
      (((hasDerivAt_id x).sub_const 1).log hn)).div_const 2 using 1 <;>
      first | rfl | (dsimp; field_simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi] at hm
  norm_num only [show (3 : ℝ)-1=2 by norm_num,he] at hr
  norm_num at hm
  have hx : v-1-1=v-2 := by ring
  rw [hx] at hm
  linarith

def p (v : ℝ) : ℝ := (v-1-lowerLog (v-2))/2

theorem upper_p {v : ℝ} (hv : 3 ≤ v) (hv4 : v ≤ 4) :
    wuUpperCoefficient v ≤ p v := by
  have h := upper_log hv hv4
  have hl := log_lower (t := v-2) (by linarith)
  unfold p
  linarith

theorem window_order : a ≤ c 4 ∧ c 4 ≤ s ∧ s < 1/3 := by
  norm_num [a,c,s,truncatedSixthLowerAlpha,truncatedSixthLowerSigma]

theorem geometry {t : ℝ} (ht : t ∈ Icc (c 4) s) :
    0 < t ∧ 0 < 1/2-t ∧ 3 ≤ u t ∧ u t ≤ 4 := by
  have ha := truncatedSixthLower_parameters.1
  have ht0 := ha.trans_le (window_order.1.trans ht.1)
  have hd : 0 < 1/2-t := by linarith [ht.2,window_order.2.2]
  refine ⟨ht0,hd,?_,?_⟩
  · apply (le_div_iff₀ ha).2
    have h : t ≤ 1/2-3*a := ht.2
    linarith
  · apply (div_le_iff₀ ha).2
    have h : 1/2-4*a ≤ t := ht.1
    linarith

def weight (t : ℝ) : ℝ := (8-24*t)/(t*(1/2-t))

def gainDensity (t : ℝ) : ℝ := weight t*(VariableUpperEnvelope.cubic (u t)-p (u t))

def deltaShared : ℝ := ∫ t in c 4..s, gainDensity t

private theorem wu1340_continuous_u : Continuous u :=
  (continuous_const.sub continuous_id).div_const _

private theorem wu1340_continuous_cubic : Continuous (fun t => VariableUpperEnvelope.cubic (u t)) := by
  unfold VariableUpperEnvelope.cubic
  have h := wu1340_continuous_u.sub (continuous_const (y := (3 : ℝ)))
  exact (continuous_const.add ((h.pow 2).div_const 4)).sub ((h.pow 3).div_const 12)

private theorem wu1340_continuous_denominator : Continuous (fun t : ℝ => t * (1/2-t)) :=
  continuous_id.mul (continuous_const.sub continuous_id)

theorem p_continuous : ContinuousOn (fun t => p (u t)) (Icc (c 4) s) := by
  have h : ContinuousOn (fun t => u t - 2) (Icc (c 4) s) :=
    wu1340_continuous_u.continuousOn.sub continuousOn_const
  have hquot : ContinuousOn (fun t => (u t - 2 - 1) / (u t - 2 + 1)) (Icc (c 4) s) :=
    (h.sub continuousOn_const).div (h.add continuousOn_const) (fun t ht => by
      change u t - 2 + 1 ≠ 0
      linarith [(geometry ht).2.2.1])
  unfold p lowerLog
  exact ((wu1340_continuous_u.continuousOn.sub continuousOn_const).sub
    ((hquot.const_mul 2).add (((hquot.pow 3).const_mul 2).div_const 3))).div_const 2

theorem density_continuous : ContinuousOn gainDensity (Icc (c 4) s) := by
  have hn : Continuous (fun t : ℝ => 8-24*t) :=
    continuous_const.sub (continuous_id.const_mul 24)
  have hw : ContinuousOn weight (Icc (c 4) s) :=
    hn.continuousOn.div wu1340_continuous_denominator.continuousOn (fun t ht =>
      mul_ne_zero (geometry ht).1.ne' (geometry ht).2.1.ne')
  exact hw.mul (wu1340_continuous_cubic.continuousOn.sub p_continuous)

theorem cubic_joint_gain :
    24*(Phase23.CP 4-Phase23.CP 3)-
      8*(VariableGIntegral.primitive s-VariableGIntegral.primitive (c 4))+deltaShared ≤
      24*(pull s-pull (c 4))-8*(∫ t in c 4..s, ClassicalSingleBounds.g t) := by
  let m := fun t => VariableUpperEnvelope.cubic (u t)/(t*(1/2-t))
  have hg := ClassicalSingleBounds.g_integrable window_order.1 window_order.2.2.le window_order.2.1
  have htg : IntervalIntegrable (fun t => t*ClassicalSingleBounds.g t) volume (c 4) s :=
    hg.continuousOn_mul continuousOn_id
  have hm : IntervalIntegrable m volume (c 4) s := by
    apply ContinuousOn.intervalIntegrable
    refine wu1340_continuous_cubic.continuousOn.div wu1340_continuous_denominator.continuousOn ?_
    intro t ht
    rw [uIcc_of_le window_order.2.1] at ht
    exact mul_ne_zero (geometry ht).1.ne' (geometry ht).2.1.ne'
  have htm : IntervalIntegrable (fun t => t*m t) volume (c 4) s :=
    hm.continuousOn_mul continuousOn_id
  have hd : IntervalIntegrable gainDensity volume (c 4) s :=
    density_continuous.intervalIntegrable_of_Icc window_order.2.1
  have hbound := intervalIntegral.integral_mono_on window_order.2.1
    (((htm.const_mul 24).sub (hm.const_mul 8)).add hd)
    ((htg.const_mul 24).sub (hg.const_mul 8)) (fun t ht => by
      obtain ⟨ht0,hdt,hu3,hu4⟩ := geometry ht
      have hn : 24*t-8 ≤ 0 := by linarith [ht.2,window_order.2.2]
      have hh := mul_le_mul_of_nonpos_left
        (div_le_div_of_nonneg_right (upper_p hu3 hu4) (mul_pos ht0 hdt).le) hn
      change _ ≤ (24*t-8)*ClassicalSingleBounds.g t at hh
      dsimp [m,gainDensity,weight]
      convert hh using 1 <;> ring)
  have eg : (∫ t in c 4..s, t*ClassicalSingleBounds.g t) = pull s-pull (c 4) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ htg
    intro t ht
    rw [uIcc_of_le window_order.2.1] at ht
    exact Phase22.pull_derivative ⟨window_order.1.trans ht.1,ht.2⟩
  have eH : (∫ t in c 4..s, m t) = VariableGIntegral.primitive s-VariableGIntegral.primitive (c 4) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hm
    intro t ht
    rw [uIcc_of_le window_order.2.1] at ht
    exact VariableGIntegral.derivative (geometry ht).1.ne' (by linarith [(geometry ht).2.1])
  have eP : (∫ t in c 4..s, t*m t) = Phase23.CP 4-Phase23.CP 3 := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -Phase23.CP (u t)) (fun t ht => ?_) htm
    · have h4 : u (c 4)=4 := by norm_num [u,a,c,truncatedSixthLowerAlpha]
      have h3 : u s=3 := by norm_num [u,a,s,truncatedSixthLowerAlpha,truncatedSixthLowerSigma]
      rw [h4,h3] at he
      linarith
    rw [uIcc_of_le window_order.2.1] at ht
    have hu : u t ≠ 0 := by linarith [(geometry ht).2.2.1]
    convert ((Phase23.CP_derivative hu).comp t
      (((hasDerivAt_const t (1/2 : ℝ)).sub (hasDerivAt_id t)).div_const a)).neg using 1
    · rfl
    · dsimp [m,u]
      field_simp [truncatedSixthLower_parameters.1.ne',(geometry ht).1.ne',
        (geometry ht).2.1.ne']
      ring
  rw [intervalIntegral.integral_add ((htm.const_mul 24).sub (hm.const_mul 8)) hd,
    intervalIntegral.integral_sub (htm.const_mul 24) (hm.const_mul 8),
    intervalIntegral.integral_sub (htg.const_mul 24) (hg.const_mul 8),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,eP,eH,eg] at hbound
  exact hbound

end

end Wu2008DoubleSieve.SharedRationalEnvelope

end

section

-- Source: AnalyticTotalThreshold

namespace Wu2008DoubleSieve.AnalyticTotalThreshold

open Real ClassicalAnalyticLeaves

open FixedCoefficientUpperEnclosure (a b)

noncomputable section

def target : ℝ := 8 * log (5000/4469)

def fifthEndpoint : ℝ :=
  2*SharpMassBalance.fifthDensity*(log b-log a)^2 +
    4*FifthClassicalShape.k*(b*(log b-log a)^2-(b-a)*(log b-log a))

def sixthEndpoint : ℝ := 4*(Phase25.outerPrimitive b-Phase25.outerPrimitive a)

def signedActual : ℝ := 24*wuLowerCoefficient (1/(2*a))-
  (SingleUpperClassicalLimit.Glin (1/3)+SingleUpperClassicalLimit.Glin FixedCoefficientUpperEnclosure.s)+
  8*wuLowerCoefficient (1/(2*b))-
  (16*SeventhEighth.J7+8*SeventhEighth.J8+8*J9)

def sixthLoss : ℝ := truncatedSixthLowerF6lin-sixthEndpoint

def fourLoss : ℝ := Phase24.newFour-
  (8*FourRoughClosedMass.I10+8*FourRoughClosedMass.I11)

def baseLoss : ℝ := 24*Phase23.alphaModel+8*wuLowerCoefficient (1/(2*b))-
  (Phase23.modelBase+32*SignedTotalCorrelation.e2+132*SignedTotalCorrelation.e43+
    24*GConvexChord.C*SignedTotalCorrelation.e54)

def gLoss : ℝ := GConvexChord.rationalG-
  88*(SignedTotalCorrelation.d43-SignedTotalCorrelation.e43)-
  16*GConvexChord.C*(SignedTotalCorrelation.d54-SignedTotalCorrelation.e54)-Phase23.gModel

def jLoss : ℝ := UnroundedPayments.weightedJUpper-
  SignedTotalCorrelation.jTwo*(SignedTotalCorrelation.d2-SignedTotalCorrelation.e2)-
  (16*SeventhEighth.J7+8*SeventhEighth.J8+8*J9)

def sharedLoss : ℝ := 24*wuLowerCoefficient (1/(2*a))-
  (SingleUpperClassicalLimit.Glin (1/3)+SingleUpperClassicalLimit.Glin FixedCoefficientUpperEnclosure.s)-
  (24*Phase23.alphaModel-Phase23.gModel+SharedRationalEnvelope.deltaShared)

end

end Wu2008DoubleSieve.AnalyticTotalThreshold

end

section

-- Source: TotalEndpointComparison

namespace Wu2008DoubleSieve.TotalEndpointComparison

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open FixedCoefficientUpperEnclosure (a b s)

open FixedCoefficientHLowerEnclosure (c)

open scoped Interval

noncomputable section

def H : ℝ := 1/(2*a)-1

def gap (w : ℝ) : ℝ := -w^3/12+3*w^2/4-5*w/2+4-4/w+4/w^2-8/(3*w^3)

def A1 : ℝ := 256/3-64/H+64/H^2-128/(3*H^3)

def A2 : ℝ := -160/3+64/H-128/(3*H^2)

def A3 : ℝ := 64/3-128/(3*H)

theorem H_pos : 0 < H := by norm_num [H,a,truncatedSixthLowerAlpha]

theorem original_gap {w : ℝ} (hw : w ≠ 0) :
    VariableUpperEnvelope.cubic (w+1)-SharedRationalEnvelope.p (w+1) = gap w := by
  unfold VariableUpperEnvelope.cubic SharedRationalEnvelope.p lowerLog gap
  have he : w+1-2+1=w := by ring
  rw [he]
  field_simp
  ring

theorem partial_fractions {w : ℝ} (hw : w ≠ 0) (hp : w+1 ≠ 0)
    (hm : H-w ≠ 0) :
    (-8/(w+1)+16/(H-w))*gap w =
      2*w^2+(4*H/3-56/3)*w+(200/3-12*H+4*H^2/3)+
      A1/w+A2/w^2+A3/w^3-144/(w+1)+16*gap H/(H-w) := by
  unfold gap A1 A2 A3
  field_simp [hw,hp,hm,H_pos.ne']
  ring

def primitive (w : ℝ) : ℝ :=
  2*w^3/3+(2*H/3-28/3)*w^2+(200/3-12*H+4*H^2/3)*w+
  A1*log w-A2/w-A3/(2*w^2)-144*log (w+1)-16*gap H*log (H-w)

theorem primitive_derivative {w : ℝ} (hw : w ≠ 0) (hp : w+1 ≠ 0)
    (hm : H-w ≠ 0) :
    HasDerivAt primitive ((-8/(w+1)+16/(H-w))*gap w) w := by
  rw [partial_fractions hw hp hm]
  have hi := hasDerivAt_id w
  have h := (((((((((hi.pow 3).const_mul 2).div_const 3).add
    ((hi.pow 2).const_mul (2*H/3-28/3))).add
    (hi.const_mul (200/3-12*H+4*H^2/3))).add
    ((hasDerivAt_log hw).const_mul A1)).sub
    ((hasDerivAt_const w A2).div hi hw)).sub
    ((hasDerivAt_const w A3).div ((hi.pow 2).const_mul 2)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hw)))).sub
    (((hi.add_const 1).log hp).const_mul 144)).sub
    ((((hasDerivAt_const w H).sub hi).log hm).const_mul (16*gap H))
  convert h using 1 <;> first | rfl | (dsimp; field_simp; ring)

theorem coordinate_geometry {t : ℝ} (ht : t ∈ Icc (c 4) s) :
    0 < Phase22.u t-1 ∧ 0 < Phase22.u t ∧ 0 < H-(Phase22.u t-1) := by
  obtain ⟨ht0,_,hu,_⟩ := SharedRationalEnvelope.geometry ht
  have ha := truncatedSixthLower_parameters.1
  have he : H-(Phase22.u t-1)=t/a := by
    unfold H Phase22.u
    field_simp
    ring
  refine ⟨by linarith,by linarith,?_⟩
  rw [he]
  exact div_pos ht0 ha

theorem pullback_derivative {t : ℝ} (ht : t ∈ Icc (c 4) s) :
    HasDerivAt (fun t => -primitive (Phase22.u t-1))
      (SharedRationalEnvelope.gainDensity t) t := by
  obtain ⟨hw,hp,hm⟩ := coordinate_geometry ht
  have ha := truncatedSixthLower_parameters.1
  have hd := primitive_derivative hw.ne'
    (by simpa only [sub_add_cancel] using hp.ne') hm.ne'
  have hc := ((((hasDerivAt_const t (1/2 : ℝ)).sub (hasDerivAt_id t)).div_const a).sub_const 1)
  have hh := (hd.comp t hc).neg
  have hg := original_gap hw.ne'
  rw [sub_add_cancel] at hg
  have hh' : HasDerivAt (fun t => -primitive (Phase22.u t-1))
      (-((-8/(Phase22.u t-1+1)+16/(H-(Phase22.u t-1)))*
        gap (Phase22.u t-1)*((0-1)/a))) t := hh
  convert hh' using 1
  unfold SharedRationalEnvelope.gainDensity SharedRationalEnvelope.weight
  rw [hg]
  unfold H Phase22.u
  obtain ⟨ht0,hdt,_,_⟩ := SharedRationalEnvelope.geometry ht
  have hn : 1-2*t ≠ 0 := by linarith
  field_simp [ha.ne',ht0.ne',hdt.ne',hn]
  ring_nf
  field_simp [show 1-t*2 ≠ 0 by linarith]
  ring

theorem shared_ftc : SharedRationalEnvelope.deltaShared = primitive 3-primitive 2 := by
  have hi : IntervalIntegrable SharedRationalEnvelope.gainDensity volume (c 4) s :=
    SharedRationalEnvelope.density_continuous.intervalIntegrable_of_Icc
    SharedRationalEnvelope.window_order.2.1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => pullback_derivative
      (uIcc_of_le SharedRationalEnvelope.window_order.2.1 ▸ ht)) hi
  have h4 : Phase22.u (c 4)-1=3 := by
    norm_num [Phase22.u,a,c,truncatedSixthLowerAlpha]
  have h3 : Phase22.u s-1=2 := by
    norm_num [Phase22.u,a,s,truncatedSixthLowerAlpha,truncatedSixthLowerSigma]
  rw [h4,h3] at he
  unfold SharedRationalEnvelope.deltaShared
  linarith only [he]

def rationalShared : ℝ := 98/3-26*H/3+4*H^2/3+A2/6+5*A3/72

theorem shared_log_endpoint : SharedRationalEnvelope.deltaShared = rationalShared+
    A1*log (3/2)-144*log (4/3)-16*gap H*log ((H-3)/(H-2)) := by
  rw [shared_ftc]
  have h2 : H-2 ≠ 0 := by norm_num [H,a,truncatedSixthLowerAlpha]
  have h3 : H-3 ≠ 0 := by norm_num [H,a,truncatedSixthLowerAlpha]
  rw [log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
    log_div (by norm_num : (4:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0),
    log_div h3 h2]
  unfold primitive rationalShared
  norm_num
  ring

def sixthRest : ℝ := Phase25.endpointRational+Phase25.qz1*log Phase25.ratioz+
  Phase25.qb1*log Phase25.ratiob+Phase25.qm1*log Phase25.ratiom+
  Phase25.qp1*log Phase25.ratiop

def quad : ℝ := 2*SharpMassBalance.fifthDensity+4*FifthClassicalShape.k*b

def lin : ℝ := 4*Phase25.kx-4*FifthClassicalShape.k*(b-a)

def rest : ℝ := Phase23.modelBase-GConvexChord.rationalG-
  UnroundedPayments.weightedJUpper+SignedTotalCorrelation.correlationGain+
  SignedTotalCorrelation.retainedResidual+(primitive 3-primitive 2)+
  4*sixthRest+47/481250-Phase24.newFour

end

end Wu2008DoubleSieve.TotalEndpointComparison

end

section

-- Source: JointJLossStrength

namespace Wu2008DoubleSieve.JointJLossStrength

open Real Set MeasureTheory SharpLogRecurrence SharpJBalance

open scoped Interval

noncomputable section

def gap : ℝ := upperLog ((1-2*s)/s)-log ((1-2*s)/s)

def mass : ℝ := log (s/b)+log ((1-b)/(1-s))

def recovery : ℝ := 8*gap*mass

theorem envelope_error_comparison {x : ℝ} (hx : 1 ≤ x) :
    (2/5)*(upperLog x-lowerLog x) ≤ upperLog x-log x := by
  have hd (t : ℝ) (ht : 1 ≤ t) :
      HasDerivAt (fun t => (upperLog t-log t)-(2/3)*(log t-lowerLog t))
        ((t-1)^6/(6*t^2*(t+1)^4)) t := by
    have h := (upper_gap_derivative ht).sub ((lower_gap_derivative ht).const_mul (2/3))
    have ht0 : t ≠ 0 := by linarith
    have ht1 : t+1 ≠ 0 := by linarith
    convert h using 1
    field_simp [ht0,ht1]
    ring
  have h := anchored_nonnegative hd (fun t ht => by positivity) hx
  have hzero : upperLog 1-log 1-(2/3)*(log 1-lowerLog 1) = 0 := by norm_num [upperLog,lowerLog]
  rw [hzero] at h
  linarith only [h]

def massPayment : ℝ := lowerLog 2+lowerLog ((s/b)/2)+lowerLog ((1-b)/(1-s))

def fixedRecovery : ℝ := 8*((2/5)*(upperLog ((1-2*s)/s)-lowerLog ((1-2*s)/s)))*massPayment

end

end Wu2008DoubleSieve.JointJLossStrength

end

section

-- Source: JointLogTotalComparison

namespace Wu2008DoubleSieve.JointLogTotalComparison

open Real SharpLogRecurrence TotalEndpointComparison

open FixedCoefficientUpperEnclosure (a b s)

noncomputable section

def V (x : ℝ) : ℝ := (3*upperLog x+2*lowerLog x)/5

theorem log_le_V {x : ℝ} (hx : 1 ≤ x) : log x ≤ V x := by
  have h := JointJLossStrength.envelope_error_comparison hx
  unfold V
  linarith only [h]

def c2 : ℝ := A1+32-SignedTotalCorrelation.jTwo

def c43 : ℝ := A1+100

def c54 : ℝ := 8*GConvexChord.C

def cH : ℝ := -16*gap H

def cD : ℝ := 2*quad*FifthClassicalShape.ell+lin

def rH : ℝ := (H-2)/(H-3)

def logTotal : ℝ := c2*log 2-c43*log (4/3)+c54*log (5/4)-cH*log rH+
  cD*log (b/a)+4*(Phase25.kx*log Phase25.ratioz+
  Phase25.qb1*log (Phase25.ratiob/Phase25.ratioz)-
  Phase25.qm1*log (Phase25.ratioz/Phase25.ratiom)+
  Phase25.qp1*log (Phase25.ratiop/Phase25.ratioz))

def logPayment : ℝ := c2*lowerLog 2-c43*V (4/3)+c54*lowerLog (5/4)-cH*V rH+
  cD*lowerLog (b/a)+4*(Phase25.kx*lowerLog Phase25.ratioz+
  Phase25.qb1*lowerLog (Phase25.ratiob/Phase25.ratioz)-
  Phase25.qm1*V (Phase25.ratioz/Phase25.ratiom)+
  Phase25.qp1*lowerLog (Phase25.ratiop/Phase25.ratioz))

def rationalTotal : ℝ := (93659430110705513357171650652119857927323371947843174795721599594191220034328633954101531603744011511272125561829536264879440499090854259031869777008018050009770568688131865949949491713752255898374400643366721928570811940362212354886070669905074206484604749019639280991609089510014174588546113/123839735061825490439251750561304259852907794318908610959950254266406351073248621917025650999420793684267454862872003827056733690407592203738501871432025302712907445246784053753902652760573765487141560345012648079809547821482827999296743694565752482390227210343873527540971466657016411000000000 : ℝ)

end

end Wu2008DoubleSieve.JointLogTotalComparison

end

section

-- Source: PsiG18Strength

namespace Wu2008DoubleSieve.PsiG18Strength

open Real Set MeasureTheory

noncomputable section

theorem C18_bounds : (1071/10000 : ℝ) < Phase18.C18 ∧ Phase18.C18 < 108/1000 := by
  have h1 := SharpLogRecurrence.log_lower (by norm_num : (1 : ℝ) ≤ 1327/814)
  have h2 := SharpLogRecurrence.log_upper (by norm_num : (1 : ℝ) ≤ 1327/814)
  have h3 := SharpLogRecurrence.log_lower (by norm_num : (1 : ℝ) ≤ 1840/1327)
  have h4 := SharpLogRecurrence.log_upper (by norm_num : (1 : ℝ) ≤ 1840/1327)
  norm_num [SharpLogRecurrence.lowerLog,SharpLogRecurrence.upperLog] at h1 h2 h3 h4
  unfold Phase18.C18 Phase18.C Phase18.Gamma
  rw [Phase11.Ctail_exact,Phase12.Cmid_exact]
  norm_num [Phase18.coupled,Phase18.U,Phase18.V,Phase16.L0,Phase16.r0,Phase14.w0]
  constructor <;> linarith only [h1,h2,h3,h4]

theorem g18_bounds : (285/1000000 : ℝ) < Phase18.g18 ∧ Phase18.g18 < 354/1000000 := by
  have hd := sub_pos.mpr Phase17.rhoCoupled_bounds.2
  have hp : 0 < HighSixPhase9.sourceP := by norm_num [HighSixPhase9.sourceP]
  have hl := mul_lt_mul_of_pos_right C18_bounds.1 hp
  have hu := mul_lt_mul_of_pos_right C18_bounds.2 hp
  have hr := Phase17.rhoCoupled_upper
  have hn := Phase17.rhoCoupled_bounds.1
  unfold Phase18.g18
  constructor
  · apply (lt_div_iff₀ hd).2
    norm_num [HighSixPhase9.sourceP] at hl ⊢
    linarith only [hl,hn]
  · apply (div_lt_iff₀ hd).2
    norm_num [HighSixPhase9.sourceP] at hu ⊢
    linarith only [hu,hr]

theorem prime_kernel_bounds {t : ℝ} (ht : t ∈ Icc HighSix.left HighSix.right) :
    1/(HighSix.left*(1/2-HighSix.left)) ≤ 1/(t*(1/2-0-t)) ∧
    1/(t*(1/2-0-t)) ≤ 1/(HighSix.right*(1/2-HighSix.right)) := by
  have ht0 : 0 < t := by norm_num [HighSix.left] at ht; linarith [ht.1]
  have hc : 0 < 1/2-t := by norm_num [HighSix.right] at ht; linarith [ht.2]
  have htl : 0 ≤ t-HighSix.left := sub_nonneg.mpr ht.1
  have hrt : 0 ≤ HighSix.right-t := sub_nonneg.mpr ht.2
  have hsl : 0 ≤ t+HighSix.left-1/2 := by norm_num [HighSix.left] at *; linarith [ht.1]
  have hsr : 0 ≤ HighSix.right+t-1/2 := by norm_num [HighSix.left,HighSix.right] at *; linarith [ht.1]
  have hdl : t*(1/2-t) ≤ HighSix.left*(1/2-HighSix.left) := by
    nlinarith only [mul_nonneg htl hsl]
  have hdr : HighSix.right*(1/2-HighSix.right) ≤ t*(1/2-t) := by
    nlinarith only [mul_nonneg hrt hsr]
  norm_num only [sub_zero]
  exact ⟨one_div_le_one_div_of_le (mul_pos ht0 hc) hdl,
    one_div_le_one_div_of_le (by norm_num [HighSix.right]) hdr⟩

theorem prime_integral_bounds :
    ((HighSix.right-HighSix.left)/(HighSix.left*(1/2-HighSix.left))) ≤ HighSix.primeIntegral 0 ∧
    HighSix.primeIntegral 0 ≤ ((HighSix.right-HighSix.left)/(HighSix.right*(1/2-HighSix.right))) := by
  have hi := HighSixDeltaLimit.prime_kernel_integrable (δ := 0) (by norm_num)
  have hab : HighSix.left ≤ HighSix.right := by norm_num [HighSix.left,HighSix.right]
  have hl := intervalIntegral.integral_mono_on hab intervalIntegrable_const hi
    (fun t ht => (prime_kernel_bounds ht).1)
  have hu := intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
    (fun t ht => (prime_kernel_bounds ht).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hl hu
  constructor
  · simpa only [HighSix.primeIntegral,div_eq_mul_inv,one_mul] using hl
  · simpa only [HighSix.primeIntegral,div_eq_mul_inv,one_mul] using hu

end

end Wu2008DoubleSieve.PsiG18Strength

end

section

-- Source: ClassicalLossBottleneck

namespace Wu2008DoubleSieve.ClassicalLossBottleneck

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpMassBalance

open PositiveSixthFTC DynamicSixthEnvelope

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

open scoped Interval

noncomputable section

theorem upper_recurrence_cap {u : ℝ} (hu : 3 ≤ u) (hu4 : u ≤ 4) :
    wuUpperCoefficient u ≤ 1+(u-3)^2/4 := by
  have hr := wuUpperCoefficient_sub_eq_integral (by norm_num : (2:ℝ) ≤ 3) hu
  have he : wuUpperCoefficient 3 = 1 := jr1965F_normalized_initial (by norm_num) le_rfl
  have hab : 2 ≤ u-1 := by linarith
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab
    (wuLowerCoefficient_div_intervalIntegrable (by norm_num) hab)
    ((by fun_prop : Continuous (fun v : ℝ => (v-2)/2)).intervalIntegrable 2 (u-1))
    (fun v hv => show wuLowerCoefficient v/v ≤ (v-2)/2 from by
      have hv0 : 0 < v := by linarith [hv.1]
      rw [show wuLowerCoefficient v = log (v-1) from
        jr1965f_normalized_firstInterval hv.1 (by linarith [hv.2])]
      have hl := log_le_sub_one_of_pos (show 0 < v-1 by linarith [hv.1])
      apply (div_le_iff₀ hv0).2
      nlinarith [sq_nonneg (v-2)])
  have hf : (∫ v in (2:ℝ)..(u-1), (v-2)/2) = (u-3)^2/4 := by
    have hd (v : ℝ) (_hv : v ∈ uIcc 2 (u-1)) :
        HasDerivAt (fun v : ℝ => (v-2)^2/4) ((v-2)/2) v := by
      convert (((hasDerivAt_id v).sub_const 2).pow 2).div_const 4 using 1 <;>
        first | rfl | (dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun v : ℝ => (v-2)/2)).intervalIntegrable 2 (u-1))]
    ring
  rw [hf] at hi
  norm_num only [show (3:ℝ)-1=2 by norm_num,he] at hr
  linarith

theorem lower_recurrence_cap {v : ℝ} (hv : 4 ≤ v) (hv5 : v ≤ 5) :
    wuLowerCoefficient v-log (v-1) ≤ (v-4)^3/36 := by
  have hr := wuLowerCoefficient_sub_eq_integral (by norm_num : (2:ℝ) ≤ 4) hv
  have hab : 3 ≤ v-1 := by linarith
  have hrecip : IntervalIntegrable (fun u : ℝ => 1/u) volume 3 (v-1) := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.div continuousOn_id (fun u hu => by
      rw [uIcc_of_le hab] at hu
      change u ≠ 0
      linarith [hu.1])
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab
    ((wuUpperCoefficient_div_intervalIntegrable (by norm_num) hab).sub hrecip)
    ((by fun_prop : Continuous (fun u : ℝ => (u-3)^2/12)).intervalIntegrable 3 (v-1))
    (fun u hu => show wuUpperCoefficient u/u-1/u ≤ (u-3)^2/12 from by
      have hu0 : 0 < u := by linarith [hu.1]
      have hc := upper_recurrence_cap hu.1 (by linarith [hu.2])
      rw [← sub_div]
      apply (div_le_iff₀ hu0).2
      have hm := mul_nonneg (sq_nonneg (u-3)) (show 0 ≤ u-3 by linarith [hu.1])
      nlinarith)
  rw [intervalIntegral.integral_sub
    (wuUpperCoefficient_div_intervalIntegrable (by norm_num) hab) hrecip,
    integral_reciprocal (by norm_num) hab] at hi
  have hf : (∫ u in (3:ℝ)..(v-1), (u-3)^2/12) = (v-4)^3/36 := by
    have hd (u : ℝ) (_hu : u ∈ uIcc 3 (v-1)) :
        HasDerivAt (fun u : ℝ => (u-3)^3/36) ((u-3)^2/12) u := by
      convert (((hasDerivAt_id u).sub_const 3).pow 3).div_const 36 using 1 <;>
        first | rfl | (dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun u : ℝ => (u-3)^2/12)).intervalIntegrable 3 (v-1))]
    ring
  rw [hf] at hi
  norm_num only [show (4:ℝ)-1=3 by norm_num,BaseRecurrenceLower.lower_four_value] at hr
  linarith

theorem initial_exact {v : ℝ} (hv : 2 ≤ v) (hv4 : v ≤ 4) :
    wuLowerCoefficient v-log (v-1) = 0 := by
  rw [show wuLowerCoefficient v = log (v-1) from jr1965f_normalized_firstInterval hv hv4]
  ring

def sixthLogRegular (x y : ℝ) : ℝ :=
  log (truncatedSixthMassClip (truncatedSixthLowerS 0 x y)-1)/
    truncatedSixthMassDenominator 0 (x,y)

def sixthLogIntegral : ℝ := 4*∫ x in a..b, ∫ y in b..s, sixthLogRegular x y

end

end Wu2008DoubleSieve.ClassicalLossBottleneck

end

section

-- Source: FourActualCapRecovery

namespace Wu2008DoubleSieve.FourActualCapRecovery

open Real Set MeasureTheory FourRoughClosedMass ClassicalLogFourBounds

open Phase24 (exactMass)



open LiLiuPrereqBuchstab SecondFunctionalFourSevenths

open scoped Interval

noncomputable section

def cap : ℝ := 4/7-(5/252)/(927/100)

def actualUpper : ℝ := 8*cap*exactMass FourLogAffine.u

def recovery : ℝ := Phase24.newFour-actualUpper

end

end Wu2008DoubleSieve.FourActualCapRecovery

end

section

-- Source: BaseGSharedActualRecovery

namespace Wu2008DoubleSieve.BaseGSharedActualRecovery

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open FixedCoefficientUpperEnclosure (a b s reciprocalPrimitive)

open FixedCoefficientHLowerEnclosure (c)

open Phase22 (u pull AP)

open Phase23 (alphaModel gModel CP)

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

open scoped Interval

noncomputable section

def kernel (p : ℝ → ℝ) (l r : ℝ) : ℝ :=
  ∫ t in l..r, (8-24*t)*(p (u t)/(t*(1/2-t))-ClassicalSingleBounds.g t)

theorem joint_exact (p P H : ℝ → ℝ) {l r : ℝ}
    (hl : a ≤ l) (hr : r ≤ s) (hlr : l ≤ r)
    (hp : Continuous p)
    (hP : ∀ v, 0 < v → HasDerivAt P (p v/v) v)
    (hH : ∀ t ∈ Icc l r, HasDerivAt H (p (u t)/(t*(1/2-t))) t)
    :
    24*(P (u l)-P (u r))-8*(H r-H l)+kernel p l r =
      24*(pull r-pull l)-8*(∫ t in l..r, ClassicalSingleBounds.g t) := by
  have ha := truncatedSixthLower_parameters.1
  have hr3 := hr.trans truncatedSixthLower_parameters.2.2.2.1.le
  have geom (t : ℝ) (ht : t ∈ Icc l r) : 0 < t ∧ 0 < 1/2-t ∧ 0 < u t := by
    have ht0 := ha.trans_le (hl.trans ht.1)
    have hd : 0 < 1/2-t := by linarith [ht.2.trans hr3]
    exact ⟨ht0,hd,div_pos hd ha⟩
  have hg := ClassicalSingleBounds.g_integrable hl hr3 hlr
  have htgi : IntervalIntegrable (fun t => t*ClassicalSingleBounds.g t) volume l r :=
    hg.continuousOn_mul continuousOn_id
  have hm : IntervalIntegrable (fun t => p (u t)/(t*(1/2-t))) volume l r := by
    apply ContinuousOn.intervalIntegrable
    apply (hp.comp (by unfold u; fun_prop)).continuousOn.div (by fun_prop)
    intro t ht
    rw [uIcc_of_le hlr] at ht
    exact mul_ne_zero (geom t ht).1.ne' (geom t ht).2.1.ne'
  have htm : IntervalIntegrable (fun t => t*(p (u t)/(t*(1/2-t)))) volume l r :=
    hm.continuousOn_mul continuousOn_id
  have ep : (∫ t in l..r, t*ClassicalSingleBounds.g t) = pull r-pull l := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ htgi
    intro t ht
    rw [uIcc_of_le hlr] at ht
    exact Phase22.pull_derivative ⟨hl.trans ht.1,ht.2.trans hr⟩
  have eP : (∫ t in l..r, t*(p (u t)/(t*(1/2-t)))) = P (u l)-P (u r) := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -P (u t)) (fun t ht => ?_) htm
    · convert he using 1; ring
    rw [uIcc_of_le hlr] at ht
    have hd := ((hP (u t) (geom t ht).2.2).comp t
      (((hasDerivAt_const t (1/2 : ℝ)).sub (hasDerivAt_id t)).div_const a)).neg
    convert hd using 1
    · rfl
    · dsimp [u]
      field_simp [ha.ne',(geom t ht).1.ne',(geom t ht).2.1.ne']
      ring
  have eH : (∫ t in l..r, p (u t)/(t*(1/2-t))) = H r-H l := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hm
    intro t ht
    exact hH t (uIcc_of_le hlr ▸ ht)
  have hk : kernel p l r =
      (8*(H r-H l)-24*(P (u l)-P (u r)))-
      (8*(∫ t in l..r, ClassicalSingleBounds.g t)-24*(pull r-pull l)) := by
    unfold kernel
    have he : (fun t => (8-24*t)*(p (u t)/(t*(1/2-t))-ClassicalSingleBounds.g t)) =
        (fun t => (8*(p (u t)/(t*(1/2-t)))-24*(t*(p (u t)/(t*(1/2-t)))))-
          (8*ClassicalSingleBounds.g t-24*(t*ClassicalSingleBounds.g t))) := by
      funext t; ring
    rw [he, intervalIntegral.integral_sub
      ((hm.const_mul 8).sub (htm.const_mul 24))
      ((hg.const_mul 8).sub (htgi.const_mul 24)),
      intervalIntegral.integral_sub (hm.const_mul 8) (htm.const_mul 24),
      intervalIntegral.integral_sub (hg.const_mul 8) (htgi.const_mul 24)]
    simp only [intervalIntegral.integral_const_mul,eH,eP,ep]
  linarith only [hk]

theorem affine_exact (j C d : ℝ) {l r : ℝ}
    (hl : a ≤ l) (hr : r ≤ s) (hlr : l ≤ r)
    :
    24*(BaseRecurrenceLower.P j C d (u l)-BaseRecurrenceLower.P j C d (u r))-
      8*(AP j C d r-AP j C d l)+kernel (fun v => C+d*(v-j)) l r =
      24*(pull r-pull l)-8*(∫ t in l..r, ClassicalSingleBounds.g t) := by
  apply joint_exact (fun v => C+d*(v-j)) (BaseRecurrenceLower.P j C d) (AP j C d)
    hl hr hlr (by fun_prop) (fun v hv => BaseRecurrenceLower.P_derivative j C d hv.ne')
  intro t ht
  have ht0 := truncatedSixthLower_parameters.1.trans_le (hl.trans ht.1)
  have ht1 : t < 1/2 := by linarith [ht.2.trans (hr.trans truncatedSixthLower_parameters.2.2.2.1.le)]
  convert! ((GVariableIntegral.reciprocal_derivative ht0 ht1).const_mul C).add
    ((GVariableIntegral.affine_derivative (j := j) ht0 ht1).const_mul d) using 1
  dsimp [u]
  ring

theorem cubic_exact :
    24*(CP 4-CP 3)-8*(VariableGIntegral.primitive s-VariableGIntegral.primitive (c 4)) +
      kernel VariableUpperEnvelope.cubic (c 4) s =
      24*(pull s-pull (c 4))-8*(∫ t in c 4..s, ClassicalSingleBounds.g t) := by
  have hl : a ≤ c 4 := by norm_num [a,c,truncatedSixthLowerAlpha]
  have hlr : c 4 ≤ s := by norm_num [a,c,s,truncatedSixthLowerAlpha,truncatedSixthLowerSigma]
  have hu4 : u (c 4) = 4 := by norm_num [u,a,c,truncatedSixthLowerAlpha]
  have hu3 : u s = 3 := by norm_num [u,a,s,truncatedSixthLowerAlpha,truncatedSixthLowerSigma]
  suffices h : 24*(CP (u (c 4))-CP (u s))-8*(VariableGIntegral.primitive s-VariableGIntegral.primitive (c 4)) +
      kernel VariableUpperEnvelope.cubic (c 4) s =
      24*(pull s-pull (c 4))-8*(∫ t in c 4..s, ClassicalSingleBounds.g t) by
    simpa only [hu4,hu3] using h
  apply joint_exact VariableUpperEnvelope.cubic CP VariableGIntegral.primitive
    hl le_rfl hlr (by unfold VariableUpperEnvelope.cubic; fun_prop)
    (fun v hv => Phase23.CP_derivative hv.ne')
  · intro t ht
    exact VariableGIntegral.derivative
      (truncatedSixthLower_parameters.1.trans_le (hl.trans ht.1)).ne'
      (by linarith [ht.2,truncatedSixthLower_parameters.2.2.2.1])

def highKernel : ℝ := kernel (fun v => (42823/151875)*v) a (c 5)

def middleKernel : ℝ := kernel (fun v => GConvexChord.C+GConvexChord.m*v) (c 5) (c 4)

def lowKernel : ℝ := kernel VariableUpperEnvelope.cubic (c 4) s-SharedRationalEnvelope.deltaShared

theorem shared_exact : AnalyticTotalThreshold.sharedLoss = highKernel+middleKernel+lowKernel := by
  unfold AnalyticTotalThreshold.sharedLoss
  have h5 : a ≤ c 5 := by norm_num [a,c,truncatedSixthLowerAlpha]
  have h54 : c 5 ≤ c 4 := by norm_num [a,c,truncatedSixthLowerAlpha]
  have h4s : c 4 ≤ s := by norm_num [a,c,s,truncatedSixthLowerAlpha,truncatedSixthLowerSigma]
  have hs3 := truncatedSixthLower_parameters.2.2.2.1.le
  have j5 := affine_exact 0 0 (42823/151875) le_rfl (h54.trans h4s) h5
  have j4 := affine_exact 0 GConvexChord.C GConvexChord.m h5 h4s h54
  have jq := cubic_exact
  have i5 := ClassicalSingleBounds.g_integrable le_rfl ((h54.trans h4s).trans hs3) h5
  have i4 := ClassicalSingleBounds.g_integrable h5 (h4s.trans hs3) h54
  have iq := ClassicalSingleBounds.g_integrable (h5.trans h54) hs3 h4s
  have ih := ClassicalSingleBounds.g_integrable (h5.trans (h54.trans h4s)) le_rfl hs3
  have e1 := intervalIntegral.integral_add_adjacent_intervals i5 i4
  have e2 := intervalIntegral.integral_add_adjacent_intervals (i5.trans i4) iq
  have e3 := intervalIntegral.integral_add_adjacent_intervals ((i5.trans i4).trans iq) ih
  have eh := ClassicalSingleBounds.high_integral_eq
  have erec : reciprocalPrimitive (1/3)-reciprocalPrimitive s = 2*log (6*a/s) := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := reciprocalPrimitive) (fun t ht => ?_) ih
    · linarith
    rw [uIcc_of_le hs3] at ht
    rw [ClassicalSingleBounds.g_high ht]
    exact GVariableIntegral.reciprocal_derivative
      (truncatedSixthLower_parameters.1.trans_le ((h5.trans (h54.trans h4s)).trans ht.1))
      (by linarith [ht.2])
  have g1 : SingleUpperClassicalLimit.Glin (1/3) = 4*∫ t in a..(1/3 : ℝ), ClassicalSingleBounds.g t := by
    simp only [SingleUpperClassicalLimit.Glin,SingleUpperClassicalLimit.Gdelta,sub_zero,ClassicalSingleBounds.g,ClassicalSingleBounds.a,a]
  have g2 : SingleUpperClassicalLimit.Glin s = 4*∫ t in a..s, ClassicalSingleBounds.g t := by
    simp only [SingleUpperClassicalLimit.Glin,SingleUpperClassicalLimit.Gdelta,sub_zero,ClassicalSingleBounds.g,ClassicalSingleBounds.a,a]
  have pa : pull a = -wuLowerCoefficient (1/(2*a)) := by
    norm_num [pull,u,a,truncatedSixthLowerAlpha]
  have ps : pull s = -log 3 := by
    have hs : u s+1=4 := by norm_num [u,a,s,truncatedSixthLowerAlpha,truncatedSixthLowerSigma]
    rw [pull,hs,BaseRecurrenceLower.lower_four_value]
  have us : u (c 5)=5 ∧ u (c 4)=4 ∧ u a=1127/200 := by
    norm_num [u,a,c,truncatedSixthLowerAlpha]
  rw [us.1,us.2.2] at j5
  rw [us.1,us.2.1] at j4
  rw [pa] at j5
  rw [ps] at jq
  rw [g1,g2]
  have eh5 : AP 0 0 (42823/151875) (c 5)-AP 0 0 (42823/151875) a =
      (42823/151875)/a*log (c 5/a) := by
    rw [log_div (truncatedSixthLower_parameters.1.trans_le h5).ne' truncatedSixthLower_parameters.1.ne']
    unfold AP GVariableIntegral.affinePrimitive
    norm_num [c]
    ring
  have eh4 : AP 0 GConvexChord.C GConvexChord.m (c 4)-AP 0 GConvexChord.C GConvexChord.m (c 5) = GConvexChord.endpoint := by
    rw [← GConvexChord.primitive_endpoint]
    unfold AP GVariableIntegral.affinePrimitive reciprocalPrimitive GConvexChord.primitive
    norm_num [c,VariableGIntegral.c,SharpSingleBalance.c,SharpSingleBalance.a,VariableGIntegral.a]
    ring
  rw [eh5] at j5
  rw [eh4] at j4
  dsimp [BaseRecurrenceLower.P] at j5
  dsimp [alphaModel,gModel,highKernel,middleKernel,lowKernel]
  simp only [mul_sub, sub_zero, zero_add] at j5 j4
  norm_num [a,ClassicalSingleBounds.a,ClassicalSingleBounds.s,s,truncatedSixthLowerAlpha,truncatedSixthLowerSigma] at j5 j4 jq e1 e2 e3 eh ⊢
  linarith

theorem kernel_integrable (p : ℝ → ℝ) {l r : ℝ}
    (hl : a ≤ l) (hr : r ≤ s) (hlr : l ≤ r) (hp : Continuous p) :
    IntervalIntegrable (fun t => (8-24*t)*(p (u t)/(t*(1/2-t))-
      ClassicalSingleBounds.g t)) volume l r := by
  have hg := ClassicalSingleBounds.g_integrable hl
    (hr.trans truncatedSixthLower_parameters.2.2.2.1.le) hlr
  have hm : IntervalIntegrable (fun t => p (u t)/(t*(1/2-t))) volume l r := by
    apply ContinuousOn.intervalIntegrable
    apply (hp.comp (by unfold u; fun_prop)).continuousOn.div (by fun_prop)
    intro t ht
    rw [uIcc_of_le hlr] at ht
    have ht0 := truncatedSixthLower_parameters.1.trans_le (hl.trans ht.1)
    have hd : 0 < 1/2-t := by linarith [ht.2,hr,truncatedSixthLower_parameters.2.2.2.1]
    exact (mul_pos ht0 hd).ne'
  exact (hm.sub hg).continuousOn_mul (by fun_prop)

theorem low_nonnegative : 0 ≤ lowKernel := by
  have hc := cubic_exact
  have hp := SharedRationalEnvelope.cubic_joint_gain
  unfold lowKernel
  linarith only [hc,hp]

theorem low_explicit : lowKernel = ∫ t in c 4..s,
    SharedRationalEnvelope.weight t*(SharedRationalEnvelope.p (u t)-wuUpperCoefficient (u t)) := by
  have h := SharedRationalEnvelope.window_order
  have hk := kernel_integrable VariableUpperEnvelope.cubic h.1 le_rfl h.2.1
    (by unfold VariableUpperEnvelope.cubic; fun_prop)
  have hd : IntervalIntegrable SharedRationalEnvelope.gainDensity volume (c 4) s :=
    SharedRationalEnvelope.density_continuous.intervalIntegrable_of_Icc h.2.1
  unfold lowKernel kernel SharedRationalEnvelope.deltaShared
  rw [← intervalIntegral.integral_sub hk hd]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp [SharedRationalEnvelope.gainDensity,SharedRationalEnvelope.weight,
    ClassicalSingleBounds.g,ClassicalSingleBounds.a,u,a]
  ring

def curvaturePrimitive (t : ℝ) : ℝ :=
  (6*t^4+(-8-24*(c 4+c 5))*t^3/3+
    (4*(c 4+c 5)+12*c 4*c 5)*t^2-8*c 4*c 5*t)/(9*a^2)

def gLogRemainder : ℝ :=
  (8/a)*(42823/151875)*(upperLog (c 5/a)-log (c 5/a))+
  8*(GConvexChord.m/a+2*GConvexChord.C)*(upperLog (c 4/c 5)-log (c 4/c 5))+
  8*VariableGIntegral.logCoefficient*(upperLog (s/c 4)-log (s/c 4))+
  8*(upperLog (6*a/s)-log (6*a/s))

theorem g_exact : AnalyticTotalThreshold.gLoss = gLogRemainder := by
  unfold AnalyticTotalThreshold.gLoss gModel
  change GConvexChord.rationalG-88*(SignedTotalCorrelation.d43-SignedTotalCorrelation.e43)-
    16*GConvexChord.C*(SignedTotalCorrelation.d54-SignedTotalCorrelation.e54)-
    ((8/a)*(42823/151875)*log (c 5/a)+8*GConvexChord.endpoint+
    8*(VariableGIntegral.primitive VariableGIntegral.s-VariableGIntegral.primitive (VariableGIntegral.c 4))+
    8*log (6*a/s)) = _
  rw [VariableGIntegral.endpoint]
  unfold GConvexChord.rationalG GConvexChord.endpoint gLogRemainder
    SignedTotalCorrelation.d43 SignedTotalCorrelation.e43 SignedTotalCorrelation.d54 SignedTotalCorrelation.e54
  dsimp [VariableGIntegral.c,SharpSingleBalance.c,SharpSingleBalance.a,c,a]
  ring

end

end Wu2008DoubleSieve.BaseGSharedActualRecovery

end

section

-- Source: FifthActualIntegralRecovery

namespace Wu2008DoubleSieve.FifthActualIntegralRecovery

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpMassBalance

open scoped Interval

noncomputable section

theorem parameter_range {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    s0 ≤ truncatedSixthLowerS 0 x y ∧ truncatedSixthLowerS 0 x y ≤ FifthClassicalShape.q := by
  constructor
  · apply (div_le_div_iff_of_pos_right truncatedSixthLower_parameters.1).2
    dsimp [s0,truncatedSixthLowerC]
    linarith [hxy.trans hy]
  · apply (div_le_div_iff_of_pos_right truncatedSixthLower_parameters.1).2
    dsimp [FifthClassicalShape.q,truncatedSixthLowerC]
    linarith [hx.trans hxy]

theorem parameters_exact : s0 = 70331/20600 ∧ FifthClassicalShape.q = 927/200 ∧
    3 < s0 ∧ s0 < 4 ∧ 4 < FifthClassicalShape.q ∧ FifthClassicalShape.q < 5 := by
  norm_num [s0,FifthClassicalShape.q,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta]

def logRegular (x y : ℝ) : ℝ :=
  log (truncatedSixthMassClip (truncatedSixthLowerS 0 x y)-1)/
    (max a x*max a y*max (2*a) (1/2-x-y))

def logIntegral : ℝ := 4*∫ y in a..b, ∫ x in a..y, logRegular x y

theorem log_continuous : Continuous (fun v : ℝ × ℝ => logRegular v.1 v.2) := by
  have hd : Continuous (fun v : ℝ × ℝ => max a v.1*max a v.2*max (2*a) (1/2-v.1-v.2)) :=
    ((continuous_const.max (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).mul
      (continuous_const.max (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ)))).mul
      (continuous_const.max ((continuous_const.sub continuous_fst).sub continuous_snd))
  have hn : Continuous (fun v : ℝ × ℝ =>
      truncatedSixthMassClip (truncatedSixthLowerS 0 v.1 v.2)-1) := by
    unfold truncatedSixthMassClip truncatedSixthLowerS truncatedSixthLowerC
    fun_prop
  have hl := hn.log (fun v => by
    have h := (truncatedSixthMass_clip_bounds (truncatedSixthLowerS 0 v.1 v.2)).1
    linarith)
  refine hl.div hd ?_
  intro v
  change max a v.1*max a v.2*max (2*a) (1/2-v.1-v.2) ≠ 0
  have ha := truncatedSixthLower_parameters.1
  exact (mul_pos (mul_pos (ha.trans_le (le_max_left _ _))
    (ha.trans_le (le_max_left _ _)))
    ((mul_pos (by norm_num : (0:ℝ)<2) ha).trans_le (le_max_left _ _))).ne'

theorem log_literal {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    logRegular x y = log (truncatedSixthLowerS 0 x y-1)/(x*y*(1/2-x-y)) := by
  have h := fifthPair_region_bounds (by norm_num : (0:ℝ) ≤ 0) (by norm_num)
    (show (x,y) ∈ fifthPairRegion from ⟨hx,hxy,hy⟩)
  unfold logRegular
  rw [truncatedSixthMass_clip_eq h.2.2.2,max_eq_right hx,max_eq_right (hx.trans hxy)]
  have hz : 2*a ≤ 1/2-x-y := by simpa [truncatedSixthLowerC] using h.2.2.1
  rw [max_eq_right hz]

theorem actual_triangle : fifthPairFlin =
    4*∫ y in a..b, ∫ x in a..y, fifthPairRegular 0 (x,y) := by
  unfold fifthPairFlin fifthPairFdelta
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le truncatedSixthLower_parameters.2.1.le] at hy
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hy.1] at hx
  simpa [truncatedSixthLowerC] using (ClassicalPositiveBounds.fifth_regular_eq hx.1 hx.2 hy.2).symm

def cap (y : ℝ) : ℝ :=
  (FifthClassicalShape.q-4-(y-a)/a)^3/(36*a^2*(1/2-2*a))

def capPrimitive (y : ℝ) : ℝ :=
  ((FifthClassicalShape.q-4)^3*(y-a)^2/2-
    (FifthClassicalShape.q-4)^2*(y-a)^3/a+
    3*(FifthClassicalShape.q-4)*(y-a)^4/(4*a^2)-(y-a)^5/(5*a^3))/
    (36*a^2*(1/2-2*a))

def recurrenceCap : ℝ := 4*(capPrimitive b-capPrimitive a)

theorem pointwise_distance {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    0 ≤ fifthPairRegular 0 (x,y)-logRegular x y ∧
      fifthPairRegular 0 (x,y)-logRegular x y ≤ cap y := by
  have ha := truncatedSixthLower_parameters.1
  have hp := parameter_range hx hxy hy
  have hs : 2 ≤ truncatedSixthLowerS 0 x y := by linarith [hp.1,parameters_exact.2.2.1]
  have hx0 := ha.trans_le hx
  have hy0 := hx0.trans_le hxy
  have hz : 0 < 1/2-x-y := by
    have hb : b < 1/4 := by norm_num [b,truncatedSixthLowerBeta]
    linarith [hxy.trans hy]
  have hd := mul_pos (mul_pos hx0 hy0) hz
  have hbase : 0 < a^2*(1/2-2*a) := by norm_num [a,truncatedSixthLowerAlpha]
  have hden : a^2*(1/2-2*a) ≤ x*y*(1/2-x-y) := by
    have h := ClassicalPositiveBounds.denominator_box ha.le ha.le hx (hx.trans hxy)
      (show x+2*y ≤ 1/2 by
        have hb : 3*b ≤ 1/2 := by norm_num [b,truncatedSixthLowerBeta]
        linarith [hxy.trans hy]) hxy
    nlinarith only [h]
  have hc0 : 0 ≤ FifthClassicalShape.q-4-(y-a)/a := by
    have hby : (y-a)/a ≤ (b-a)/a := div_le_div_of_nonneg_right (by linarith) ha.le
    have hb : 0 ≤ FifthClassicalShape.q-4-(b-a)/a := by
      norm_num [FifthClassicalShape.q,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta]
    linarith
  have hnum : wuLowerCoefficient (truncatedSixthLowerS 0 x y)-
      log (truncatedSixthLowerS 0 x y-1) ≤ (FifthClassicalShape.q-4-(y-a)/a)^3/36 := by
    by_cases h4 : truncatedSixthLowerS 0 x y ≤ 4
    · rw [ClassicalLossBottleneck.initial_exact hs h4]
      positivity
    · have hr := ClassicalLossBottleneck.lower_recurrence_cap (le_of_not_ge h4)
        (hp.2.trans parameters_exact.2.2.2.2.2.le)
      have hh : truncatedSixthLowerS 0 x y-4 ≤ FifthClassicalShape.q-4-(y-a)/a := by
        calc
          _ ≤ (1/2-2*a-(y-a))/a-4 := sub_le_sub_right
            (div_le_div_of_nonneg_right (show 1/2-0-x-y ≤ 1/2-2*a-(y-a) by linarith) ha.le) 4
          _ = _ := by unfold FifthClassicalShape.q; rw [sub_div]; ring
      have hm := pow_le_pow_left₀ (show 0 ≤ truncatedSixthLowerS 0 x y-4 by linarith) hh 3
      linarith
  rw [ClassicalPositiveBounds.fifth_regular_eq hx hxy hy,log_literal hx hxy hy,← sub_div]
  refine ⟨div_nonneg (sub_nonneg.mpr (lower_ge_log hs)) hd.le,?_⟩
  have h := (div_le_div_of_nonneg_right hnum hd.le).trans
    (div_le_div_of_nonneg_left (by positivity) hbase hden)
  simpa only [cap,div_div,mul_assoc] using h

theorem cap_derivative (y : ℝ) : HasDerivAt capPrimitive ((y-a)*cap y) y := by
  have h := ((((((hasDerivAt_id y).sub_const a).pow 2).const_mul ((FifthClassicalShape.q-4)^3)).div_const 2).sub
    (((((hasDerivAt_id y).sub_const a).pow 3).const_mul ((FifthClassicalShape.q-4)^2)).div_const a)).add
    (((((hasDerivAt_id y).sub_const a).pow 4).const_mul (3*(FifthClassicalShape.q-4))).div_const (4*a^2))
  have hh := (h.sub (((((hasDerivAt_id y).sub_const a).pow 5)).div_const (5*a^3))).div_const (36*a^2*(1/2-2*a))
  convert hh using 1 <;> first | rfl |
    (dsimp [cap]; field_simp [truncatedSixthLower_parameters.1.ne']; ring)

theorem integral_distance : 0 ≤ fifthPairFlin-logIntegral ∧
    fifthPairFlin-logIntegral ≤ recurrenceCap := by
  have ha := truncatedSixthLower_parameters
  have hc : Continuous (fun v : ℝ × ℝ => fifthPairRegular 0 (v.1,v.2)) :=
    fifthPair_regular_continuous.comp (f := fun v : ℝ × ℝ => (0,v)) (by fun_prop)
  have hd := hc.sub log_continuous
  have hm (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
      Continuous (fun y : ℝ => ∫ x in a..y, f (x,y)) := by
    apply gamma5Gain_moving_integral (f := fun y x : ℝ => f (x,y))
    · exact hf.comp (f := fun v : ℝ × ℝ => (v.2,v.1)) (by fun_prop)
    · fun_prop
    · fun_prop
  have hn : 0 ≤ ∫ y in a..b, ∫ x in a..y, fifthPairRegular 0 (x,y)-logRegular x y := by
    apply intervalIntegral.integral_nonneg ha.2.1.le
    intro y hy
    apply intervalIntegral.integral_nonneg hy.1
    intro x hx
    exact (pointwise_distance hx.1 hx.2 hy.2).1
  have hup : (∫ y in a..b, ∫ x in a..y, fifthPairRegular 0 (x,y)-logRegular x y) ≤
      ∫ y in a..b, (y-a)*cap y := by
    apply intervalIntegral.integral_mono_on ha.2.1.le (hm _ hd |>.intervalIntegrable a b)
      ((by unfold cap; fun_prop : Continuous (fun y : ℝ => (y-a)*cap y)).intervalIntegrable a b)
    intro y hy
    have h := intervalIntegral.integral_mono_on (μ := volume) hy.1
      ((hd.comp (f := fun x : ℝ => (x,y)) (by fun_prop)).intervalIntegrable a y)
      (intervalIntegrable_const (c := cap y)) (fun x hx => (pointwise_distance hx.1 hx.2 hy.2).2)
    simpa only [intervalIntegral.integral_const,smul_eq_mul,Function.comp_apply] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => cap_derivative y)
    ((by unfold cap; fun_prop : Continuous (fun y : ℝ => (y-a)*cap y)).intervalIntegrable a b)] at hup
  have he : fifthPairFlin-logIntegral =
      4*∫ y in a..b, ∫ x in a..y, fifthPairRegular 0 (x,y)-logRegular x y := by
    rw [actual_triangle]
    have hin (y : ℝ) := intervalIntegral.integral_sub (μ := volume)
      ((hc.comp (f := fun x : ℝ => (x,y)) (by fun_prop)).intervalIntegrable a y)
      ((log_continuous.comp (f := fun x : ℝ => (x,y)) (by fun_prop)).intervalIntegrable a y)
    simp only [Function.comp_apply] at hin
    simp_rw [hin]
    rw [intervalIntegral.integral_sub (hm _ hc |>.intervalIntegrable a b)
      (hm _ log_continuous |>.intervalIntegrable a b)]
    unfold logIntegral
    ring
  rw [he]
  unfold recurrenceCap
  constructor <;> linarith only [hn,hup]

open FifthClassicalShape SharpLogRecurrence

end

end Wu2008DoubleSieve.FifthActualIntegralRecovery

end

section

-- Source: FifthLogTotalMagnitude

namespace Wu2008DoubleSieve.FifthLogTotalMagnitude

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpMassBalance SharpLogRecurrence

open scoped Interval

noncomputable section

def lo (z : ℝ) : ℝ := lowerLog (4/3)+lowerLog (3/2)+lowerLog ((z-1)/2)

def hi (z : ℝ) : ℝ := JointLogTotalComparison.V (4/3)+JointLogTotalComparison.V (3/2)+
  JointLogTotalComparison.V ((z-1)/2)

def f0 : ℝ := lo s0/s0

def slope : ℝ := (lo FifthClassicalShape.q/FifthClassicalShape.q-f0)/(FifthClassicalShape.q-s0)

def cap : ℝ := 1/(FifthClassicalShape.q-1)+
  (hi FifthClassicalShape.q-FifthClassicalShape.q/(FifthClassicalShape.q-1))/s0

theorem endpoint_logs {z : ℝ} (hz : 3 ≤ z) : lo z ≤ log (z-1) ∧ log (z-1) ≤ hi z := by
  have he : log (z-1) = log (4/3:ℝ)+log (3/2:ℝ)+log ((z-1)/2) := by
    rw [← log_mul (by norm_num : (4/3:ℝ) ≠ 0) (by norm_num : (3/2:ℝ) ≠ 0)]
    rw [← log_mul (by norm_num : (4/3:ℝ)*(3/2) ≠ 0) (show (z-1)/2 ≠ 0 by linarith)]
    congr 1
    ring
  have h1 := log_lower (by norm_num : (1:ℝ) ≤ 4/3)
  have h2 := log_lower (by norm_num : (1:ℝ) ≤ 3/2)
  have h3 := log_lower (show 1 ≤ (z-1)/2 by linarith)
  have h4 := JointLogTotalComparison.log_le_V (by norm_num : (1:ℝ) ≤ 4/3)
  have h5 := JointLogTotalComparison.log_le_V (by norm_num : (1:ℝ) ≤ 3/2)
  have h6 := JointLogTotalComparison.log_le_V (show 1 ≤ (z-1)/2 by linarith)
  unfold lo hi
  rw [he]
  constructor <;> linarith only [h1,h2,h3,h4,h5,h6]

theorem log_tangent {t m : ℝ} (ht : 0 < t) (hm : 0 < m) :
    log t ≤ log m+(t-m)/m := by
  have h := log_le_sub_one_of_pos (div_pos ht hm)
  rw [log_div ht.ne' hm.ne'] at h
  have he : t/m-1=(t-m)/m := by field_simp
  rw [he] at h
  linarith only [h]

theorem log_chord {l t r : ℝ} (hl : 0 < l) (hlt : l ≤ t) (htr : t ≤ r) (hlr : l < r) :
    ((r-t)*log l+(t-l)*log r)/(r-l) ≤ log t := by
  have ht := hl.trans_le hlt
  have hr := ht.trans_le htr
  have h1 := mul_le_mul_of_nonneg_left (log_tangent hl ht) (sub_nonneg.mpr htr)
  have h2 := mul_le_mul_of_nonneg_left (log_tangent hr ht) (sub_nonneg.mpr hlt)
  apply (div_le_iff₀ (sub_pos.mpr hlr)).2
  have he : (r-t)*(log t+(l-t)/t)+(t-l)*(log t+(r-t)/t) = log t*(r-l) := by
    field_simp
    ring
  linarith only [h1,h2,he]

theorem scalar_bounds {z : ℝ} (hz : s0 ≤ z) (hq : z ≤ FifthClassicalShape.q) :
    f0+slope*(z-s0) ≤ log (z-1)/z ∧ log (z-1)/z ≤ cap := by
  have hp := FifthClassicalShape.parameters
  have hs : 0 < s0 := by linarith [hp.1]
  have hz0 := hs.trans_le hz
  have hq0 := hs.trans hp.2.1
  have hd := sub_pos.mpr hp.2.1
  have hL := (endpoint_logs hp.1.le).1
  have hQ := endpoint_logs (show 3 ≤ FifthClassicalShape.q by linarith [hp.1,hp.2.1])
  have hc := log_chord (show 0 < s0-1 by linarith [hp.1])
    (show s0-1 ≤ z-1 by linarith) (show z-1 ≤ FifthClassicalShape.q-1 by linarith)
    (show s0-1 < FifthClassicalShape.q-1 by linarith [hp.2.1])
  have hh1 := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hq)
  have hh2 := mul_le_mul_of_nonneg_left hQ.1 (sub_nonneg.mpr hz)
  have hch : ((FifthClassicalShape.q-z)*lo s0+(z-s0)*lo FifthClassicalShape.q)/
      (FifthClassicalShape.q-s0) ≤ log (z-1) := by
    apply (div_le_iff₀ hd).2
    have hc' := (div_le_iff₀ (show 0 < (FifthClassicalShape.q-1)-(s0-1) by linarith)).1 hc
    nlinarith only [hh1,hh2,hc']
  have hsl : 0 ≤ slope := by
    norm_num [slope,f0,lo,FifthClassicalShape.q,s0,lowerLog,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta]
  have hid : (((FifthClassicalShape.q-z)*lo s0+(z-s0)*lo FifthClassicalShape.q)/
      (FifthClassicalShape.q-s0))/z = f0+slope*(z-s0)*(FifthClassicalShape.q/z) := by
    unfold slope f0
    field_simp
    ring
  have hlower := div_le_div_of_nonneg_right hch hz0.le
  rw [hid] at hlower
  have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ FifthClassicalShape.q/z from (le_div_iff₀ hz0).2 (by simpa using hq))
    (mul_nonneg hsl (sub_nonneg.mpr hz))
  constructor
  · nlinarith only [hlower,hmul]
  · have ht := log_tangent (show 0 < z-1 by linarith [hp.1,hz])
      (show 0 < FifthClassicalShape.q-1 by linarith [hp.1,hp.2.1])
    have hc0 : 0 ≤ hi FifthClassicalShape.q-FifthClassicalShape.q/(FifthClassicalShape.q-1) := by
      norm_num [hi,JointLogTotalComparison.V,lowerLog,upperLog,FifthClassicalShape.q,a,truncatedSixthLowerAlpha]
    rw [show z-1-(FifthClassicalShape.q-1)=z-FifthClassicalShape.q by ring] at ht
    have hdiv := div_le_div_of_nonneg_right (show log (z-1) ≤ hi FifthClassicalShape.q+
        (z-FifthClassicalShape.q)/(FifthClassicalShape.q-1) by linarith only [ht,hQ.2]) hz0.le
    have hrec := div_le_div_of_nonneg_left hc0 hs hz
    have he : (hi FifthClassicalShape.q+(z-FifthClassicalShape.q)/(FifthClassicalShape.q-1))/z =
      1/(FifthClassicalShape.q-1)+(hi FifthClassicalShape.q-
      FifthClassicalShape.q/(FifthClassicalShape.q-1))/z := by field_simp; ring
    rw [he] at hdiv
    unfold cap
    linarith only [hdiv,hrec]

def kernel (p k x y : ℝ) : ℝ := (p+k*(2*b-x-y))/(x*y)

def inner (p k y : ℝ) : ℝ := ((p+k*(2*b-y))*(log y-log a)-k*(y-a))/y

def primitive (p k y : ℝ) : ℝ := (p/2+k*b)*(log y-log a)^2-k*(y-a)*(log y-log a)

def endpoint (p k : ℝ) : ℝ := 2*p*(log b-log a)^2+
  4*k*(b*(log b-log a)^2-(b-a)*(log b-log a))

private theorem wu1842_kernel_integrable (p k : ℝ) {y : ℝ} (hy : a ≤ y) :
    IntervalIntegrable (fun x => kernel p k x y) volume a y := by
  have ha := truncatedSixthLower_parameters.1
  apply ContinuousOn.intervalIntegrable
  unfold kernel
  exact (continuousOn_const.add (continuousOn_const.mul
    ((continuousOn_const.sub continuousOn_id).sub continuousOn_const))).div
    (continuousOn_id.mul continuousOn_const) (fun x hx => by
      rw [uIcc_of_le hy] at hx
      exact mul_ne_zero (ha.trans_le hx.1).ne' (ha.trans_le hy).ne')

theorem inner_ftc (p k : ℝ) {y : ℝ} (hy : a ≤ y) :
    (∫ x in a..y, kernel p k x y) = inner p k y := by
  have ha := truncatedSixthLower_parameters.1
  have hy0 := ha.trans_le hy
  have hn (x : ℝ) (hx : x ∈ uIcc a y) : x ≠ 0 := by
    rw [uIcc_of_le hy] at hx
    exact (ha.trans_le hx.1).ne'
  have hi := wu1842_kernel_integrable p k hy
  have hd (x : ℝ) (hx : x ∈ uIcc a y) : HasDerivAt
      (fun x => ((p+k*(2*b-y))*log x-k*x)/y) (kernel p k x y) x := by
    convert (((hasDerivAt_log (hn x hx)).const_mul (p+k*(2*b-y))).sub
      ((hasDerivAt_id x).const_mul k) |>.div_const y) using 1 <;>
      first | rfl | (dsimp [kernel]; field_simp [hn x hx,hy0.ne']; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  dsimp [inner]
  ring

theorem primitive_derivative (p k : ℝ) {y : ℝ} (hy : a ≤ y) :
    HasDerivAt (primitive p k) (inner p k y) y := by
  have hlog := (hasDerivAt_log (truncatedSixthLower_parameters.1.trans_le hy).ne').sub_const (log a)
  convert ((hlog.pow 2).const_mul (p/2+k*b)).sub
    ((((hasDerivAt_id y).sub_const a).const_mul k).mul hlog) using 1 <;>
    first | rfl | (dsimp [inner]; field_simp [(truncatedSixthLower_parameters.1.trans_le hy).ne']; ring)

theorem endpoint_comparison (p k : ℝ)
    (h : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      kernel p k x y ≤ FifthActualIntegralRecovery.logRegular x y) :
    endpoint p k ≤ FifthActualIntegralRecovery.logIntegral := by
  have hp := truncatedSixthLower_parameters
  have hm : Continuous (fun y : ℝ => ∫ x in a..y, FifthActualIntegralRecovery.logRegular x y) := by
    apply gamma5Gain_moving_integral (f := fun y x : ℝ => FifthActualIntegralRecovery.logRegular x y)
    · exact FifthActualIntegralRecovery.log_continuous.comp (f := fun v : ℝ × ℝ => (v.2,v.1)) (by fun_prop)
    · fun_prop
    · fun_prop
  have hn (y : ℝ) (hy : y ∈ uIcc a b) : y ≠ 0 := by
    rw [uIcc_of_le hp.2.1.le] at hy
    exact (hp.1.trans_le hy.1).ne'
  have hil : ContinuousOn (fun y : ℝ => log y-log a) (uIcc a b) :=
    (continuousOn_id.log (fun y hy => hn y hy)).sub continuousOn_const
  have hi : IntervalIntegrable (inner p k) volume a b := by
    apply ContinuousOn.intervalIntegrable
    unfold inner
    exact (((continuousOn_const.add (continuousOn_const.mul
      (continuousOn_const.sub continuousOn_id))).mul hil).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).div
      continuousOn_id (fun y hy => hn y hy)
  have hpoint (y : ℝ) (hy : y ∈ Icc a b) : inner p k y ≤
      ∫ x in a..y, FifthActualIntegralRecovery.logRegular x y := by
    rw [← inner_ftc p k hy.1]
    exact intervalIntegral.integral_mono_on hy.1 (wu1842_kernel_integrable p k hy.1)
      ((FifthActualIntegralRecovery.log_continuous.comp (f := fun x : ℝ => (x,y))
        (by fun_prop)).intervalIntegrable a y) (fun x hx => h x y hx.1 hx.2 hy.2)
  have hh := intervalIntegral.integral_mono_on hp.2.1.le hi (hm.intervalIntegrable a b) hpoint
  have hd (y : ℝ) (hy : y ∈ uIcc a b) := primitive_derivative p k
    (show a ≤ y by rw [uIcc_of_le hp.2.1.le] at hy; exact hy.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi] at hh
  unfold endpoint FifthActualIntegralRecovery.logIntegral
  dsimp [primitive] at hh
  linarith only [hh]

theorem endpoint_upper_comparison (p k : ℝ)
    (h : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      FifthActualIntegralRecovery.logRegular x y ≤ kernel p k x y) :
    FifthActualIntegralRecovery.logIntegral ≤ endpoint p k := by
  have hp := truncatedSixthLower_parameters
  have hm : Continuous (fun y : ℝ => ∫ x in a..y, FifthActualIntegralRecovery.logRegular x y) := by
    apply gamma5Gain_moving_integral (f := fun y x : ℝ => FifthActualIntegralRecovery.logRegular x y)
    · exact FifthActualIntegralRecovery.log_continuous.comp (f := fun v : ℝ × ℝ => (v.2,v.1)) (by fun_prop)
    · fun_prop
    · fun_prop
  have hn (y : ℝ) (hy : y ∈ uIcc a b) : y ≠ 0 := by
    rw [uIcc_of_le hp.2.1.le] at hy
    exact (hp.1.trans_le hy.1).ne'
  have hil : ContinuousOn (fun y : ℝ => log y-log a) (uIcc a b) :=
    (continuousOn_id.log (fun y hy => hn y hy)).sub continuousOn_const
  have hi : IntervalIntegrable (inner p k) volume a b := by
    apply ContinuousOn.intervalIntegrable
    unfold inner
    exact (((continuousOn_const.add (continuousOn_const.mul
      (continuousOn_const.sub continuousOn_id))).mul hil).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).div
      continuousOn_id (fun y hy => hn y hy)
  have hpoint (y : ℝ) (hy : y ∈ Icc a b) : (∫ x in a..y, FifthActualIntegralRecovery.logRegular x y) ≤ inner p k y := by
    rw [← inner_ftc p k hy.1]
    have hik := wu1842_kernel_integrable p k hy.1
    exact intervalIntegral.integral_mono_on hy.1
      ((FifthActualIntegralRecovery.log_continuous.comp (f := fun x : ℝ => (x,y))
        (by fun_prop)).intervalIntegrable a y) hik (fun x hx => h x y hx.1 hx.2 hy.2)
  have hh := intervalIntegral.integral_mono_on hp.2.1.le (hm.intervalIntegrable a b) hi hpoint
  have hd (y : ℝ) (hy : y ∈ uIcc a b) := primitive_derivative p k
    (show a ≤ y by rw [uIcc_of_le hp.2.1.le] at hy; exact hy.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi] at hh
  unfold endpoint FifthActualIntegralRecovery.logIntegral
  dsimp [primitive] at hh
  linarith only [hh]

theorem kernel_bounds {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    kernel (f0/a) (slope/a^2) x y ≤ FifthActualIntegralRecovery.logRegular x y ∧
    FifthActualIntegralRecovery.logRegular x y ≤ kernel (cap/a) 0 x y := by
  have ha := truncatedSixthLower_parameters.1
  have hx0 := ha.trans_le hx
  have hy0 := hx0.trans_le hxy
  have hp := FifthActualIntegralRecovery.parameter_range hx hxy hy
  have hh := scalar_bounds hp.1 hp.2
  have h1 := div_le_div_of_nonneg_right hh.1 (mul_pos ha (mul_pos hx0 hy0)).le
  have h2 := div_le_div_of_nonneg_right hh.2 (mul_pos ha (mul_pos hx0 hy0)).le
  have hz : 0 < 1/2-x-y := by
    have hb : b < 1/4 := by norm_num [b,truncatedSixthLowerBeta]
    linarith [hxy.trans hy]
  rw [FifthActualIntegralRecovery.log_literal hx hxy hy]
  constructor
  · convert h1 using 1 <;>
      (dsimp [kernel,s0,truncatedSixthLowerS,truncatedSixthLowerC];
       field_simp [ha.ne',hx0.ne',hy0.ne',hz.ne']; ring)
  · convert h2 using 1 <;>
      (dsimp [kernel,truncatedSixthLowerS,truncatedSixthLowerC];
       field_simp [ha.ne',hx0.ne',hy0.ne',hz.ne']; ring)

theorem integral_bounds : endpoint (f0/a) (slope/a^2) ≤ FifthActualIntegralRecovery.logIntegral ∧
    FifthActualIntegralRecovery.logIntegral ≤ endpoint (cap/a) 0 :=
  ⟨endpoint_comparison _ _ (fun _ _ hx hxy hy => (kernel_bounds hx hxy hy).1),
   endpoint_upper_comparison _ _ (fun _ _ hx hxy hy => (kernel_bounds hx hxy hy).2)⟩

def dLower : ℝ := lowerLog (b/a)

def dUpper : ℝ := JointLogTotalComparison.V (b/a)

theorem log_ratio_bounds : dLower ≤ log b-log a ∧ log b-log a ≤ dUpper := by
  have h : (1:ℝ) ≤ b/a := by norm_num [a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta]
  rw [← log_div (by norm_num [b,truncatedSixthLowerBeta]) (by norm_num [a,truncatedSixthLowerAlpha])]
  exact ⟨log_lower h,JointLogTotalComparison.log_le_V h⟩

end

end Wu2008DoubleSieve.FifthLogTotalMagnitude

end

section

-- Source: HighSharedKernelMagnitude

namespace Wu2008DoubleSieve.HighSharedKernelMagnitude

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open FixedCoefficientUpperEnclosure (a b s)

open FixedCoefficientHLowerEnclosure (c)

open Phase22 (u)

open BaseGSharedActualRecovery

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

open scoped Interval

noncomputable section

def lowerPrimitive (x : ℝ) : ℝ := (8/3)*log x+8/x-4/x^2+16/(9*x^3)

theorem lowerPrimitive_derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt lowerPrimitive (lowerLog (x-1)/x) x := by
  have h := ((((hasDerivAt_log hx.ne').const_mul (8/3)).add
    ((hasDerivAt_const x (8:ℝ)).div (hasDerivAt_id x) hx.ne')).sub
    ((hasDerivAt_const x (4:ℝ)).div ((hasDerivAt_id x).pow 2) (pow_ne_zero _ hx.ne'))).add
    ((hasDerivAt_const x (16:ℝ)).div (((hasDerivAt_id x).pow 3).const_mul 9)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hx.ne')))
  convert h using 1 <;> first | rfl | (dsimp [lowerLog]; field_simp [hx.ne']; ring)

theorem log_two_refined : (29712/42875:ℝ) ≤ log 2 ∧ log 2 ≤ 3566251/5145000 := by
  have h1 := log_lower (by norm_num : (1:ℝ) ≤ 4/3)
  have h2 := log_lower (by norm_num : (1:ℝ) ≤ 3/2)
  have h3 := JointLogTotalComparison.log_le_V (by norm_num : (1:ℝ) ≤ 4/3)
  have h4 := JointLogTotalComparison.log_le_V (by norm_num : (1:ℝ) ≤ 3/2)
  have he : log (4/3:ℝ)+log (3/2:ℝ)=log 2 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  norm_num [JointLogTotalComparison.V,upperLog,lowerLog] at h1 h2 h3 h4
  constructor <;> linarith only [h1,h2,h3,h4,he]

theorem initial_sandwich {v : ℝ} (hv : 3 ≤ v) (hv5 : v ≤ 5) :
    1+lowerPrimitive (v-1)-lowerPrimitive 2 ≤ wuUpperCoefficient v ∧
    wuUpperCoefficient v ≤ 1+
      (3*(upperPrimitive (v-1)-upperPrimitive 2)+
       2*(lowerPrimitive (v-1)-lowerPrimitive 2))/5 := by
  have ho : (2:ℝ) ≤ v-1 := by linarith
  have hiL : IntervalIntegrable (fun x => lowerLog (x-1)/x) volume 2 (v-1) := by
    have hn (x : ℝ) (hx : x ∈ uIcc (2:ℝ) (v-1)) : 0 < x := by
      rw [uIcc_of_le ho] at hx
      linarith [hx.1]
    have h : ContinuousOn (fun x : ℝ => x-1) (uIcc 2 (v-1)) :=
      continuousOn_id.sub continuousOn_const
    have hq : ContinuousOn (fun x : ℝ => (x-1-1)/(x-1+1)) (uIcc 2 (v-1)) :=
      (h.sub continuousOn_const).div (h.add continuousOn_const) (fun x hx => by
        change x-1+1 ≠ 0
        linarith [hn x hx])
    unfold lowerLog
    exact (((hq.const_mul 2).add (((hq.pow 3).const_mul 2).div_const 3)).div
      continuousOn_id (fun x hx => (hn x hx).ne')).intervalIntegrable
  have hiU : IntervalIntegrable (fun x => upperLog (x-1)/x) volume 2 (v-1) := by
    have hp (x : ℝ) (hx : x ∈ uIcc (2:ℝ) (v-1)) : 0 < x-1 := by
      rw [uIcc_of_le ho] at hx
      linarith [hx.1]
    have h : ContinuousOn (fun x : ℝ => x-1) (uIcc 2 (v-1)) :=
      continuousOn_id.sub continuousOn_const
    have hnum : ContinuousOn (fun x : ℝ => (x-1-1)*((x-1)^2+10*(x-1)+1))
        (uIcc 2 (v-1)) :=
      (h.sub continuousOn_const).mul (((h.pow 2).add (h.const_mul 10)).add continuousOn_const)
    have hden : ContinuousOn (fun x : ℝ => 6*(x-1)*(x-1+1)) (uIcc 2 (v-1)) :=
      (h.const_mul 6).mul (h.add continuousOn_const)
    have hc : ContinuousOn (fun x => upperLog (x-1)) (uIcc 2 (v-1)) := by
      exact hnum.div hden (fun x hx => by
        change 6*(x-1)*(x-1+1) ≠ 0
        have := hp x hx
        positivity)
    exact (hc.div continuousOn_id (fun x hx => by
      change x ≠ 0
      linarith [hp x hx])).intervalIntegrable
  have hi := wuLowerCoefficient_div_intervalIntegrable (by norm_num : (0:ℝ)<2) ho
  have eL := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => lowerPrimitive_derivative (by rw [uIcc_of_le ho] at hx; linarith [hx.1])) hiL
  have eU := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => upperPrimitive_derivative (by rw [uIcc_of_le ho] at hx; exact hx.1)) hiU
  have hl := intervalIntegral.integral_mono_on ho hiL hi (fun x hx => by
    rw [show wuLowerCoefficient x = log (x-1) from
      jr1965f_normalized_firstInterval hx.1 (by linarith [hx.2])]
    exact div_le_div_of_nonneg_right (log_lower (by linarith [hx.1])) (by linarith [hx.1]))
  have hu := intervalIntegral.integral_mono_on ho hi
    (((hiU.const_mul 3).add (hiL.const_mul 2)).div_const 5) (fun x hx => by
      rw [show wuLowerCoefficient x = log (x-1) from
        jr1965f_normalized_firstInterval hx.1 (by linarith [hx.2])]
      have h := div_le_div_of_nonneg_right
        (JointLogTotalComparison.log_le_V (show 1 ≤ x-1 by linarith [hx.1]))
        (show 0 ≤ x by linarith [hx.1])
      convert h using 1
      unfold JointLogTotalComparison.V
      ring)
  have hr := wuUpperCoefficient_sub_eq_integral (by norm_num : (2:ℝ)≤3) hv
  have hinit : wuUpperCoefficient 3=1 := jr1965F_normalized_initial (by norm_num) le_rfl
  norm_num only [show (3:ℝ)-1=2 by norm_num,hinit] at hr
  rw [eL] at hl
  simp_rw [show ∀ z : ℝ, z/5=z*(5:ℝ)⁻¹ from fun z => div_eq_mul_inv z 5] at hu
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add (hiU.const_mul 3) (hiL.const_mul 2),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,eL,eU] at hu
  constructor <;> linarith only [hl,hu,hr]

theorem upper_five_sandwich :
    (541588/385875:ℝ) ≤ wuUpperCoefficient 5 ∧
    wuUpperCoefficient 5 ≤ 9044059/6431250 := by
  have h := initial_sandwich (by norm_num : (3:ℝ)≤5) le_rfl
  have h2 := log_two_refined
  have h32 := log_lower (by norm_num : (1:ℝ)≤3/2)
  have h3 : (29712/42875:ℝ)+lowerLog (3/2) ≤ log 3 := by
    have he : log 3=log 2+log (3/2:ℝ) := by
      rw [← log_mul (by norm_num) (by norm_num)]; norm_num
    rw [he]; linarith only [h2.1,h32]
  have he : log (4:ℝ)=2*log 2 := by
    have h := log_pow (2:ℝ) 2
    norm_num at h
    exact h
  norm_num [lowerPrimitive,upperPrimitive,he,lowerLog] at h h3
  constructor <;> linarith only [h.1,h.2,h2.1,h2.2,h3]

theorem lower_ratio_four {x : ℝ} (hx : 4 ≤ x) : log 3/4 ≤ wuLowerCoefficient x/x := by
  have hf := monotoneOn_jr1965f (by norm_num : (4:ℝ) ∈ Ioi 0)
    (show x ∈ Ioi 0 by change 0 < x; linarith) hx
  have he : 0 < 2*exp eulerMascheroniConstant := by positivity
  have h := div_le_div_of_nonneg_right hf he.le
  have h4 := BaseRecurrenceLower.lower_four_value
  have hx0 : x ≠ 0 := by linarith
  have hx4 : wuLowerCoefficient x/x = jr1965f x/(2*exp eulerMascheroniConstant) := by
    unfold wuLowerCoefficient; field_simp
  rw [hx4]
  have h44 : wuLowerCoefficient 4/4 = jr1965f 4/(2*exp eulerMascheroniConstant) := by
    unfold wuLowerCoefficient; ring
  rw [← h44,h4] at h
  exact h

theorem upper_high_lower {v : ℝ} (hv : 5 ≤ v) :
    wuUpperCoefficient 5+(log 3/4)*(v-5) ≤ wuUpperCoefficient v := by
  have ho : (4:ℝ) ≤ v-1 := by linarith
  have hr := wuUpperCoefficient_sub_eq_integral (by norm_num : (2:ℝ)≤5) hv
  have hm := intervalIntegral.integral_mono_on ho (intervalIntegrable_const)
    (wuLowerCoefficient_div_intervalIntegrable (by norm_num) ho)
    (fun x hx => lower_ratio_four hx.1)
  norm_num only [show (5:ℝ)-1=4 by norm_num] at hr
  rw [intervalIntegral.integral_const] at hm
  simp only [smul_eq_mul] at hm
  linarith only [hr,hm]

theorem high_pointwise {v : ℝ} (hv : 5 ≤ v) (_hvc : v ≤ 1127/200) :
    (1845671/520931250:ℝ) ≤ (42823/151875)*v-wuUpperCoefficient v ∧
    (42823/151875)*v-wuUpperCoefficient v ≤
      65413/10418625+(1183/151875)*(v-5) := by
  have h5 := upper_five_sandwich
  have ha := SharpSingleBalance.upper_ratio_antitone (by norm_num : (0:ℝ)<5) hv
  have hv0 : 0 < v := by linarith
  have ha' := (div_le_iff₀ hv0).1 (ha.trans (div_le_div_of_nonneg_right h5.2 (by norm_num)))
  have hl := upper_high_lower hv
  have h3 := log_three_bounds.1
  have hp := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (v-5)/4 by positivity)
  constructor
  · nlinarith only [ha',hv]
  · linarith only [hl,h5.1,hp]

theorem high_geometry {t : ℝ} (ht : t ∈ Icc a (c 5)) :
    0 < t ∧ 0 < 1/2-t ∧ 5 ≤ u t ∧ u t ≤ 1127/200 := by
  have ha := truncatedSixthLower_parameters.1
  have ht0 := ha.trans_le ht.1
  have hd : 0 < 1/2-t := by norm_num [c,a,truncatedSixthLowerAlpha] at ht; linarith
  refine ⟨ht0,hd,?_,?_⟩
  · apply (le_div_iff₀ ha).2
    have h : t ≤ 1/2-5*a := ht.2
    linarith
  · apply (div_le_iff₀ ha).2
    norm_num [a,truncatedSixthLowerAlpha] at ht ⊢
    linarith only [ht.1]

theorem high_weight {t : ℝ} (ht : t ∈ Icc a (c 5)) :
    (100:ℝ) ≤ SharedRationalEnvelope.weight t ∧ SharedRationalEnvelope.weight t ≤ 200 := by
  have hg := high_geometry ht
  have hd := mul_pos hg.1 hg.2.1
  unfold SharedRationalEnvelope.weight
  constructor
  · apply (le_div_iff₀ hd).2
    have hp := mul_nonneg (show 0 ≤ c 5-t by linarith [ht.2])
      (show 0 ≤ 74-100*(t+c 5) by norm_num [c,a,truncatedSixthLowerAlpha] at ht ⊢; linarith)
    norm_num [c,a,truncatedSixthLowerAlpha] at hp
    nlinarith only [hp]
  · apply (div_le_iff₀ hd).2
    have hp := mul_nonneg (show 0 ≤ t-a by linarith [ht.1])
      (show 0 ≤ 124-200*(t+a) by norm_num [c,a,truncatedSixthLowerAlpha] at ht ⊢; linarith)
    norm_num [a,truncatedSixthLowerAlpha] at hp
    nlinarith only [hp]

theorem kernel_density (p : ℝ → ℝ) (t : ℝ) :
    (8-24*t)*(p (u t)/(t*(1/2-t))-ClassicalSingleBounds.g t) =
      SharedRationalEnvelope.weight t*(p (u t)-wuUpperCoefficient (u t)) := by
  dsimp [SharedRationalEnvelope.weight,ClassicalSingleBounds.g,ClassicalSingleBounds.a,u,a]
  ring

theorem middle_pointwise {v : ℝ} (hv : v ∈ Icc (4:ℝ) 5) :
    GConvexChord.C+GConvexChord.m*v-wuUpperCoefficient v ≤
      (65413/10418625)+(11/40-GConvexChord.m) := by
  have ho : v-1 ≤ (4:ℝ) := by linarith [hv.2]
  have hr := wuUpperCoefficient_sub_eq_integral (show 2 ≤ v by linarith [hv.1]) hv.2
  have hm := intervalIntegral.integral_mono_on ho
    (wuLowerCoefficient_div_intervalIntegrable (show 0 < v-1 by linarith [hv.1]) ho)
    (intervalIntegrable_const (c := (11/40:ℝ))) (fun x hx => by
      rw [show wuLowerCoefficient x=log (x-1) from
        jr1965f_normalized_firstInterval (by linarith [hx.1,hv.1]) hx.2]
      have h := GConvexChord.density_monotone
        (show x+1 ∈ Icc (4:ℝ) 5 by constructor <;> linarith [hx.1,hx.2,hv.1])
        (by norm_num : (5:ℝ) ∈ Icc (4:ℝ) 5) (by linarith [hx.2])
      have he : GConvexChord.density (x+1)=log (x-1)/x := by
        unfold GConvexChord.density; congr 2 <;> ring
      rw [he] at h
      norm_num [GConvexChord.density] at h
      linarith only [h,log_three_bounds.2])
  norm_num only [show (5:ℝ)-1=4 by norm_num] at hr
  rw [intervalIntegral.integral_const] at hm
  simp only [smul_eq_mul] at hm
  have h5 := upper_five_sandwich.1
  norm_num [GConvexChord.C,GConvexChord.m,GConvexChord.r4,GConvexChord.r5] at *
  linarith only [hr,hm,h5,hv.1]

theorem middle_weight {t : ℝ} (ht : t ∈ Icc (c 5) (c 4)) :
    0 ≤ SharedRationalEnvelope.weight t ∧ SharedRationalEnvelope.weight t ≤ 110 := by
  have ht0 : 0 < t := by norm_num [c,a,truncatedSixthLowerAlpha] at ht; linarith
  have hd : 0 < 1/2-t := by norm_num [c,a,truncatedSixthLowerAlpha] at ht; linarith
  have hn : 0 ≤ 8-24*t := by norm_num [c,a,truncatedSixthLowerAlpha] at ht; linarith
  unfold SharedRationalEnvelope.weight
  refine ⟨div_nonneg hn (mul_pos ht0 hd).le,?_⟩
  apply (div_le_iff₀ (mul_pos ht0 hd)).2
  have hp := mul_nonneg (show 0 ≤ t-c 5 by linarith [ht.1])
    (show 0 ≤ 79-110*(t+c 5) by norm_num [c,a,truncatedSixthLowerAlpha] at ht ⊢; linarith)
  norm_num [a,c,truncatedSixthLowerAlpha] at hp
  nlinarith only [hp]

theorem low_weight {t : ℝ} (ht : t ∈ Icc (c 4) s) :
    0 ≤ SharedRationalEnvelope.weight t ∧ SharedRationalEnvelope.weight t ≤ 55 := by
  have hg := SharedRationalEnvelope.geometry ht
  have hd := mul_pos hg.1 hg.2.1
  have hn : 0 ≤ 8-24*t := by norm_num [s,truncatedSixthLowerSigma,truncatedSixthLowerAlpha] at ht; linarith [ht.2]
  unfold SharedRationalEnvelope.weight
  refine ⟨div_nonneg hn hd.le,?_⟩
  apply (div_le_iff₀ hd).2
  have hp := mul_nonneg (show 0 ≤ t-c 4 by linarith [ht.1])
    (show 0 ≤ 103/2-55*(t+c 4) by norm_num [a,c,s,truncatedSixthLowerAlpha,truncatedSixthLowerSigma] at ht ⊢; linarith)
  norm_num [a,c,truncatedSixthLowerAlpha] at hp
  nlinarith only [hp]

end

end Wu2008DoubleSieve.HighSharedKernelMagnitude

end

section

-- Source: JointSharedTightEnclosure

namespace Wu2008DoubleSieve.JointSharedTightEnclosure

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open FixedCoefficientUpperEnclosure (a b s)

open FixedCoefficientHLowerEnclosure (c)

open Phase22 (u)

open BaseGSharedActualRecovery

open HighSharedKernelMagnitude (initial_sandwich lowerPrimitive log_two_refined)

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

open scoped Interval

noncomputable section

theorem four_sandwich : (34832/30375:ℝ) ≤ wuUpperCoefficient 4 ∧
    wuUpperCoefficient 4 ≤ 287/250 := by
  have h := initial_sandwich (by norm_num : (3:ℝ)≤4) (by norm_num)
  have hl := log_lower (by norm_num : (1:ℝ)≤3/2)
  have hu := JointLogTotalComparison.log_le_V (by norm_num : (1:ℝ)≤3/2)
  have h2 := log_two_refined
  have he : log (3:ℝ)=log 2+log (3/2:ℝ) := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  norm_num [lowerPrimitive,upperPrimitive,he,lowerLog,JointLogTotalComparison.V,upperLog] at h hl hu
  constructor <;> linarith only [h.1,h.2,hl,hu,h2.1,h2.2]

theorem curvature_upper {v : ℝ} (hv : v ∈ Icc (4:ℝ) 5) :
    (1+1/(v-2)-log (v-2))/(v-1)^2 ≤ 1/11 := by
  have h2 : 0 < v-2 := by linarith [hv.1]
  have hi : 1/(v-2) ≤ (1/2:ℝ) := by
    apply (div_le_iff₀ h2).2; linarith [hv.1]
  have hl := log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ v-2 by linarith [hv.1])
  have hs : (9:ℝ) ≤ (v-1)^2 := by nlinarith [hv.1]
  apply (div_le_iff₀ (sq_pos_of_pos (show 0 < v-1 by linarith [hv.1]))).2
  linarith only [hi,hl,hs,log_two_refined.1]

def reverseUpper (v : ℝ) : ℝ := v^2/22-wuUpperCoefficient v

def reverseDensity (v : ℝ) : ℝ := v/11-GConvexChord.density v

theorem reverse_upper_derivative {v : ℝ} (hv : v ∈ Icc (4:ℝ) 5) :
    HasDerivAt reverseUpper (reverseDensity v) v := by
  convert (((hasDerivAt_id v).pow 2).div_const 22).sub (GConvexChord.upper_derivative hv) using 1 <;>
    first | rfl | (dsimp [reverseDensity]; ring)

theorem reverse_density_derivative {v : ℝ} (hv : v ∈ Icc (4:ℝ) 5) :
    HasDerivAt reverseDensity (1/11-(1+1/(v-2)-log (v-2))/(v-1)^2) v := by
  exact ((hasDerivAt_id v).div_const 11).sub (GConvexChord.density_derivative hv)

theorem reverse_density_monotone : MonotoneOn reverseDensity (Icc (4:ℝ) 5) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro v hv; exact (reverse_density_derivative hv).continuousAt.continuousWithinAt
  · intro v hv; exact (reverse_density_derivative (interior_subset hv)).differentiableAt.differentiableWithinAt
  · intro v hv
    rw [(reverse_density_derivative (interior_subset hv)).deriv]
    exact sub_nonneg.mpr (curvature_upper (interior_subset hv))

theorem reverse_upper_convex : ConvexOn ℝ (Icc (4:ℝ) 5) reverseUpper := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
  · intro v hv; exact (reverse_upper_derivative hv).continuousAt.continuousWithinAt
  · intro v hv; exact (reverse_upper_derivative (interior_subset hv)).differentiableAt.differentiableWithinAt
  · intro v hv w hw hvw
    rw [(reverse_upper_derivative (interior_subset hv)).deriv,
      (reverse_upper_derivative (interior_subset hw)).deriv]
    exact reverse_density_monotone (interior_subset hv) (interior_subset hw) hvw

theorem true_chord_sandwich {v : ℝ} (hv : v ∈ Icc (4:ℝ) 5) :
    (v-4)*(5-v)/144 ≤ (5-v)*wuUpperCoefficient 4+(v-4)*wuUpperCoefficient 5-wuUpperCoefficient v ∧
    (5-v)*wuUpperCoefficient 4+(v-4)*wuUpperCoefficient 5-wuUpperCoefficient v ≤ (v-4)*(5-v)/22 := by
  have hl := GCurvatureChord.corrected_upper_convex.2
    (by norm_num : (4:ℝ) ∈ Icc (4:ℝ) 5) (by norm_num : (5:ℝ) ∈ Icc (4:ℝ) 5)
    (show 0 ≤ 5-v by linarith [hv.2]) (show 0 ≤ v-4 by linarith [hv.1])
    (show (5-v)+(v-4)=1 by ring)
  have hu := reverse_upper_convex.2
    (by norm_num : (4:ℝ) ∈ Icc (4:ℝ) 5) (by norm_num : (5:ℝ) ∈ Icc (4:ℝ) 5)
    (show 0 ≤ 5-v by linarith [hv.2]) (show 0 ≤ v-4 by linarith [hv.1])
    (show (5-v)+(v-4)=1 by ring)
  simp only [smul_eq_mul,show (5-v)*4+(v-4)*5=v by ring] at hl hu
  dsimp [GCurvatureChord.correctedUpper,reverseUpper] at hl hu
  constructor <;> nlinarith only [hl,hu]

def middleLo (v : ℝ) : ℝ :=
  (5-v)*(GConvexChord.r4-287/250)+(v-4)*(GConvexChord.r5-9044059/6431250)+(v-4)*(5-v)/144

def middleHi (v : ℝ) : ℝ :=
  (5-v)*(GConvexChord.r4-34832/30375)+(v-4)*(GConvexChord.r5-541588/385875)+(v-4)*(5-v)/22

theorem middle_pointwise {v : ℝ} (hv : v ∈ Icc (4:ℝ) 5) :
    middleLo v ≤ GConvexChord.C+GConvexChord.m*v-wuUpperCoefficient v ∧
    GConvexChord.C+GConvexChord.m*v-wuUpperCoefficient v ≤ middleHi v := by
  have hc := true_chord_sandwich hv
  have h4 := four_sandwich
  have h5 := HighSharedKernelMagnitude.upper_five_sandwich
  have h4l := mul_le_mul_of_nonneg_left h4.1 (show 0 ≤ 5-v by linarith [hv.2])
  have h4u := mul_le_mul_of_nonneg_left h4.2 (show 0 ≤ 5-v by linarith [hv.2])
  have h5l := mul_le_mul_of_nonneg_left h5.1 (show 0 ≤ v-4 by linarith [hv.1])
  have h5u := mul_le_mul_of_nonneg_left h5.2 (show 0 ≤ v-4 by linarith [hv.1])
  dsimp [middleLo,middleHi,GConvexChord.C,GConvexChord.m] at *
  constructor <;> nlinarith only [hc.1,hc.2,h4l,h4u,h5l,h5u]

theorem p_derivative {v : ℝ} (hv : 3 ≤ v) :
    HasDerivAt SharedRationalEnvelope.p
      (1/2-2/(v-1)^2-2*(v-3)^2/(v-1)^4) v := by
  have hn : v-1 ≠ 0 := by linarith
  have hd := (((hasDerivAt_id v).sub_const 3).div ((hasDerivAt_id v).sub_const 1) hn)
  have hh := (((hasDerivAt_id v).sub_const 1).sub
    ((hd.const_mul 2).add ((hd.pow 3).const_mul (2/3)))).div_const 2
  convert! hh using 1
  · funext x
    dsimp [SharedRationalEnvelope.p,lowerLog]
    rw [show x-2-1=x-3 by ring,show x-2+1=x-1 by ring]
    ring
  · dsimp; field_simp [hn]; ring

theorem initial_derivative {v : ℝ} (hv : 3 ≤ v) (hv5 : v ≤ 5) :
    HasDerivAt wuUpperCoefficient (log (v-2)/(v-1)) v := by
  have h := (hasDerivAt_mul_jr1965F (show 2 < v by linarith)).div_const
    (2*exp eulerMascheroniConstant)
  have he : wuLowerCoefficient (v-1)=log (v-2) := by
    simpa only [wuLowerCoefficient,show v-1-1=v-2 by ring] using
      jr1965f_normalized_firstInterval (s := v-1) (by linarith) (by linarith)
  have hn : v-1 ≠ 0 := by linarith
  have he' : jr1965f (v-1)/(2*exp eulerMascheroniConstant)=log (v-2)/(v-1) := by
    rw [← he]; unfold wuLowerCoefficient; field_simp [hn]
  exact h.congr_deriv he'

theorem low_derivative_error {v : ℝ} (hv : v ∈ Icc (3:ℝ) 4) :
    1/2-2/(v-1)^2-2*(v-3)^2/(v-1)^4-log (v-2)/(v-1) ≤ (v-3)^2/36 := by
  have hn : 0 < v-1 := by linarith [hv.1]
  have hl := div_le_div_of_nonneg_right (log_lower (show 1 ≤ v-2 by linarith [hv.1])) hn.le
  have hid : 1/2-2/(v-1)^2-2*(v-3)^2/(v-1)^4-lowerLog (v-2)/(v-1) =
      (v-3)^3*(3*(v-3)+8)/(6*(v-1)^4) := by
    unfold lowerLog
    have he : v-2+1=v-1 := by ring
    rw [he]; field_simp [hn.ne']; ring
  have hz : 0 ≤ v-3 ∧ v-3 ≤ 1 := by constructor <;> linarith [hv.1,hv.2]
  have hz0 := hz.1
  have hz1 : 0 ≤ 1-(v-3) := by linarith only [hz.2]
  have hp : 0 ≤ (v-3)^4+8*(v-3)^3+6*(v-3)^2+16*(1-(v-3)) := by positivity
  have hq : (v-3)^3*(3*(v-3)+8)/(6*(v-1)^4) ≤ (v-3)^2/36 := by
    apply (div_le_iff₀ (show 0 < 6*(v-1)^4 by positivity)).2
    have hm := mul_nonneg (sq_nonneg (v-3)) hp
    nlinarith only [hm]
  linarith only [hl,hid,hq]

theorem low_pointwise {v : ℝ} (hv : v ∈ Icc (3:ℝ) 4) :
    0 ≤ SharedRationalEnvelope.p v-wuUpperCoefficient v ∧
    SharedRationalEnvelope.p v-wuUpperCoefficient v ≤ (v-3)^3/108 := by
  let F : ℝ → ℝ := fun x => (x-3)^3/108-(SharedRationalEnvelope.p x-wuUpperCoefficient x)
  have hd (x : ℝ) (hx : x ∈ Icc (3:ℝ) 4) : HasDerivAt F
      ((x-3)^2/36-(1/2-2/(x-1)^2-2*(x-3)^2/(x-1)^4-log (x-2)/(x-1))) x := by
    convert (((((hasDerivAt_id x).sub_const 3).pow 3).div_const 108).sub
      ((p_derivative hx.1).sub (initial_derivative hx.1 (by linarith [hx.2])))) using 1 <;>
      first | rfl | (dsimp; ring)
  have hm : MonotoneOn F (Icc (3:ℝ) 4) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [(hd x (interior_subset hx)).deriv]
      exact sub_nonneg.mpr (low_derivative_error (interior_subset hx))
  have h := hm (by norm_num : (3:ℝ) ∈ Icc (3:ℝ) 4) hv hv.1
  have he : wuUpperCoefficient 3=1 := jr1965F_normalized_initial (by norm_num) le_rfl
  have hzero : F 3=0 := by norm_num [F,SharedRationalEnvelope.p,lowerLog,he]
  rw [hzero] at h
  dsimp only [F] at h
  exact ⟨sub_nonneg.mpr (SharedRationalEnvelope.upper_p hv.1 hv.2),by linarith only [h]⟩

def weighted (p : ℝ → ℝ) (l r : ℝ) : ℝ := ∫ t in l..r, SharedRationalEnvelope.weight t*p (u t)

private theorem wu1843_weight_continuousOn {S : Set ℝ}
    (h : ∀ t ∈ S, t * (1/2-t) ≠ 0) : ContinuousOn SharedRationalEnvelope.weight S := by
  have hn : Continuous (fun t : ℝ => 8-24*t) :=
    continuous_const.sub (continuous_id.const_mul 24)
  have hd : Continuous (fun t : ℝ => t*(1/2-t)) :=
    continuous_id.mul (continuous_const.sub continuous_id)
  exact hn.continuousOn.div hd.continuousOn h

theorem weighted_integrable (p : ℝ → ℝ) (hp : Continuous p) {l r : ℝ}
    (hl : a ≤ l) (hr : r ≤ s) (ho : l ≤ r) :
    IntervalIntegrable (fun t => SharedRationalEnvelope.weight t*p (u t)) volume l r := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.mul
  · apply wu1843_weight_continuousOn
    intro t ht
    rw [uIcc_of_le ho] at ht
    have ht0 := truncatedSixthLower_parameters.1.trans_le (hl.trans ht.1)
    have hd : 0 < 1/2-t := by linarith [ht.2,hr,truncatedSixthLower_parameters.2.2.2.1]
    exact mul_ne_zero ht0.ne' hd.ne'
  · exact (hp.comp (by unfold u; fun_prop)).continuousOn

theorem middle_geometry {t : ℝ} (ht : t ∈ Icc (c 5) (c 4)) :
    0 < t ∧ 0 < 1/2-t ∧ u t ∈ Icc (4:ℝ) 5 := by
  have ha := truncatedSixthLower_parameters.1
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [a,c,truncatedSixthLowerAlpha] at ht; linarith
  · norm_num [a,c,truncatedSixthLowerAlpha] at ht; linarith
  · apply (le_div_iff₀ ha).2
    have h : t ≤ 1/2-4*a := ht.2; linarith
  · apply (div_le_iff₀ ha).2
    have h : 1/2-5*a ≤ t := ht.1; linarith

theorem middle_full_weight_enclosure :
    weighted middleLo (c 5) (c 4) ≤ middleKernel ∧
    middleKernel ≤ weighted middleHi (c 5) (c 4) := by
  have hl : a ≤ c 5 := by norm_num [a,c,truncatedSixthLowerAlpha]
  have hr : c 4 ≤ s := SharedRationalEnvelope.window_order.2.1
  have ho : c 5 ≤ c 4 := by norm_num [a,c,truncatedSixthLowerAlpha]
  have hk := kernel_integrable (fun v => GConvexChord.C+GConvexChord.m*v) hl hr ho (by fun_prop)
  have hiL := weighted_integrable middleLo (by unfold middleLo; fun_prop) hl hr ho
  have hiH := weighted_integrable middleHi (by unfold middleHi; fun_prop) hl hr ho
  constructor
  · apply intervalIntegral.integral_mono_on ho hiL hk
    intro t ht
    rw [HighSharedKernelMagnitude.kernel_density (fun v => GConvexChord.C+GConvexChord.m*v)]
    exact mul_le_mul_of_nonneg_left (middle_pointwise (middle_geometry ht).2.2).1
      (HighSharedKernelMagnitude.middle_weight ht).1
  · apply intervalIntegral.integral_mono_on ho hk hiH
    intro t ht
    rw [HighSharedKernelMagnitude.kernel_density (fun v => GConvexChord.C+GConvexChord.m*v)]
    exact mul_le_mul_of_nonneg_left (middle_pointwise (middle_geometry ht).2.2).2
      (HighSharedKernelMagnitude.middle_weight ht).1

theorem low_full_weight_enclosure : 0 ≤ lowKernel ∧
    lowKernel ≤ weighted (fun v => (v-3)^3/108) (c 4) s := by
  have ho := SharedRationalEnvelope.window_order
  have hp := SharedRationalEnvelope.p_continuous
  have hU : ContinuousOn (fun t => wuUpperCoefficient (u t)) (Icc (c 4) s) := by
    apply continuousOn_wuUpperCoefficient.comp (by unfold u; fun_prop)
    intro t ht
    change 0 < u t
    linarith [(SharedRationalEnvelope.geometry ht).2.2.1]
  have hw : ContinuousOn SharedRationalEnvelope.weight (Icc (c 4) s) :=
    wu1843_weight_continuousOn (fun t ht => mul_ne_zero (SharedRationalEnvelope.geometry ht).1.ne'
      (SharedRationalEnvelope.geometry ht).2.1.ne')
  have hi := (hw.mul (hp.sub hU)).intervalIntegrable_of_Icc (μ := volume) ho.2.1
  refine ⟨low_nonnegative,?_⟩
  rw [low_explicit]
  apply intervalIntegral.integral_mono_on ho.2.1 hi
    (weighted_integrable (fun v => (v-3)^3/108) (by fun_prop) ho.1 le_rfl ho.2.1)
  intro t ht
  exact mul_le_mul_of_nonneg_left
    (low_pointwise ⟨(SharedRationalEnvelope.geometry ht).2.2.1,(SharedRationalEnvelope.geometry ht).2.2.2⟩).2
    (HighSharedKernelMagnitude.low_weight ht).1

end

end Wu2008DoubleSieve.JointSharedTightEnclosure

end

section

-- Source: SixthFullRationalEnclosure

namespace Wu2008DoubleSieve.SixthFullRationalEnclosure

open Real Set MeasureTheory SharpLogRecurrence JointLogTotalComparison TotalEndpointComparison

open ClassicalLossBottleneck ClassicalAnalyticLeaves SharpMassBalance

open PositiveSixthFTC DynamicSixthEnvelope

open scoped Interval

noncomputable section

def firstA : ℝ := 1/(464*a^4*b*(1/2-2*b))

def poly (r : ℝ) : ℝ := 8/3-4*r+2*r^2-(2/3)*r^3

def originalRatio : ℝ := 2*a/(1/2-a)

def sCap : ℝ := poly originalRatio/(1/2-b)

def secondA : ℝ := sCap/a*((1/(2*a)^3+1/b^3)/464)

def payment : ℝ :=
  firstA*((lam-a-b)^5-(lam-2*b)^5)/5+
  secondA*((lam-a-b)^4-(lam-2*b)^4)

theorem payment_rational : payment =
    12668392205825669083051546998568581059/184907485620484188577841127859200000000 := by
  norm_num [payment,firstA,secondA,sCap,poly,originalRatio,lam,a,b,
    truncatedSixthLowerAlpha,truncatedSixthLowerBeta]

end

end Wu2008DoubleSieve.SixthFullRationalEnclosure

end

section

-- Source: JFourRemainingMagnitude

namespace Wu2008DoubleSieve.JFourRemainingMagnitude

open Real Set MeasureTheory FourRoughClosedMass ClassicalLogFourBounds

open FourLogAffine (ell)

open scoped Interval

noncomputable section

namespace FourLower

def c : ℝ := lam-beta

def A : ℝ := SharpLogRecurrence.lowerLog ((lam-alpha)/beta)+alpha/c

def Z (z : ℝ) : ℝ := -A*ell z-ell z^2/2-z/c

def F (y : ℝ) : ℝ :=
  (-ell y^2/2+(1-A)*ell y+(A-1+beta/c))/y+log y/c

def H (x : ℝ) : ℝ := F beta*log x-
  (ell x^2/2+(A-2)*ell x+(3-2*A-beta/c))/x-log x^2/(2*c)

end FourLower

def jLowerReal : ℝ :=
  16*JCubicActualMass.fullMass 1 3 SharpJBalance.s (1/3)+
  8*JCubicActualMass.fullMass (1/3) 1 SharpJBalance.a (1/3)+
  8*JCubicActualMass.fullMass (1-2*SharpJBalance.s) 1 SharpJBalance.b SharpJBalance.s

def actualJ : ℝ := 16*SeventhEighth.J7+8*SeventhEighth.J8+8*J9

end

end Wu2008DoubleSieve.JFourRemainingMagnitude

end

section

-- Source: JCorrelatedResidualTight

namespace Wu2008DoubleSieve.JCorrelatedResidualTight

open Real SharpLogRecurrence SharpJBalance JCubicPrimitive JCubicActualMass

open JFourRemainingMagnitude

noncomputable section

def C (v : ℝ) : ℝ := 2*v+(2/3)*v^3

def R (v w l r : ℝ) : ℝ :=
  2*(v-w)*(1/(1-r)-1/(1-l))+(2/3)*(rationalPart v w r-rationalPart v w l)

theorem cross_log {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (hl1 : l < 1) (hr1 : r < 1) :
    log (crossRatio l r) = log (r/l)+log ((1-l)/(1-r)) := by
  have h1 : 1-l ≠ 0 := by linarith
  have h2 : 1-r ≠ 0 := by linarith
  dsimp [crossRatio]
  rw [log_div (mul_ne_zero hr.ne' h1) (mul_ne_zero hl.ne' h2),
    log_mul hr.ne' h1,log_mul hl.ne' h2,log_div hr.ne' hl.ne',log_div h1 h2]
  ring

end

end Wu2008DoubleSieve.JCorrelatedResidualTight

end

section

-- Source: ExactWeightTripleEnclosure

namespace Wu2008DoubleSieve.ExactWeightTripleEnclosure

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open FixedCoefficientUpperEnclosure (a s)

open FixedCoefficientHLowerEnclosure (c)

open Phase22 (u)

open BaseGSharedActualRecovery

open JointSharedTightEnclosure (weighted weighted_integrable middleLo middleHi)

open scoped Interval

noncomputable section

def poly (A B C D t : ℝ) : ℝ := A+B*t+C*t^2+D*t^3

def algebraic (B C D t : ℝ) : ℝ :=
  (24*B+4*C+2*D)*t+(12*C+2*D)*t^2+8*D*t^3

def primitive (A B C D t : ℝ) : ℝ :=
  16*A*log t+8*poly A B C D (1/2)*log (1/2-t)+algebraic B C D t

theorem primitive_derivative (A B C D t : ℝ) (ht : t ≠ 0) (hh : 1/2-t ≠ 0) :
    HasDerivAt (primitive A B C D)
      (SharedRationalEnvelope.weight t*poly A B C D t) t := by
  have hd := ((hasDerivAt_const t (1/2:ℝ)).sub (hasDerivAt_id t)).log hh
  convert! (((hasDerivAt_log ht).const_mul (16*A)).add
    (hd.const_mul (8*poly A B C D (1/2)))).add
    ((((hasDerivAt_id t).const_mul (24*B+4*C+2*D)).add
      (((hasDerivAt_id t).pow 2).const_mul (12*C+2*D))).add
      (((hasDerivAt_id t).pow 3).const_mul (8*D))) using 1
  dsimp [SharedRationalEnvelope.weight,poly]
  have hn : 1-t*2 ≠ 0 := by intro he; apply hh; linarith
  field_simp [ht,hh,hn]
  ring

def payment (A B C D l r : ℝ) : ℝ :=
  16*A*log (r/l)-8*poly A B C D (1/2)*log ((1/2-l)/(1/2-r))+
    algebraic B C D r-algebraic B C D l

theorem full_ftc (A B C D l r : ℝ) (hl : 0 < l) (hr : r < 1/2) (ho : l ≤ r) :
    (∫ t in l..r, SharedRationalEnvelope.weight t*poly A B C D t) =
      payment A B C D l r := by
  have geom (t : ℝ) (ht : t ∈ uIcc l r) : t ≠ 0 ∧ 1/2-t ≠ 0 := by
    rw [uIcc_of_le ho] at ht
    constructor <;> linarith [ht.1,ht.2]
  have hi : IntervalIntegrable (fun t => SharedRationalEnvelope.weight t*poly A B C D t) volume l r := by
    have hw : ContinuousOn SharedRationalEnvelope.weight (uIcc l r) := by
      have hn : Continuous (fun t : ℝ => 8-24*t) :=
        continuous_const.sub (continuous_id.const_mul 24)
      have hd : Continuous (fun t : ℝ => t*(1/2-t)) :=
        continuous_id.mul (continuous_const.sub continuous_id)
      exact hn.continuousOn.div hd.continuousOn (fun t ht =>
        mul_ne_zero (geom t ht).1 (geom t ht).2)
    have hp : Continuous (poly A B C D) := by
      unfold poly
      fun_prop
    exact (hw.mul hp.continuousOn).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => primitive_derivative A B C D t (geom t ht).1 (geom t ht).2) hi]
  unfold primitive payment
  rw [log_div (by linarith : r ≠ 0) hl.ne',
    log_div (by linarith : 1/2-l ≠ 0) (by linarith : 1/2-r ≠ 0)]
  ring

def shifted (j A B C D t : ℝ) : ℝ :=
  poly A B C D (u t-j)

def tA (j A B C D : ℝ) : ℝ := poly A B C D (1/(2*a)-j)

def tB (j B C D : ℝ) : ℝ := -(B+2*C*(1/(2*a)-j)+3*D*(1/(2*a)-j)^2)/a

def tC (j C D : ℝ) : ℝ := (C+3*D*(1/(2*a)-j))/a^2

def tD (D : ℝ) : ℝ := -D/a^3

theorem shifted_eq (j A B C D t : ℝ) : shifted j A B C D t =
    poly (tA j A B C D) (tB j B C D) (tC j C D) (tD D) t := by
  dsimp [shifted, tA, tB, tC, tD, poly, u]
  field_simp [truncatedSixthLower_parameters.1.ne']
  ring

def pay (j A B C D l r : ℝ) : ℝ :=
  payment (tA j A B C D) (tB j B C D) (tC j C D) (tD D) l r

theorem shifted_ftc (j A B C D l r : ℝ) (hl : 0 < l) (hr : r < 1/2) (ho : l ≤ r) :
    (∫ t in l..r, SharedRationalEnvelope.weight t*shifted j A B C D t) =
      pay j A B C D l r := by
  simp_rw [shifted_eq]
  exact full_ftc _ _ _ _ _ _ hl hr ho

def highLo (v : ℝ) : ℝ := (1845671/520931250)*v/5

def highHi (v : ℝ) : ℝ := 65413/10418625+(1183/151875)*(v-5)

def highLower : ℝ := pay 0 0 ((1845671/520931250)/5) 0 0 a (c 5)

def highUpper : ℝ := pay 5 (65413/10418625) (1183/151875) 0 0 a (c 5)

def middleLower : ℝ := pay 4 (GConvexChord.r4-287/250)
  ((GConvexChord.r5-9044059/6431250)-(GConvexChord.r4-287/250)+1/144) (-1/144) 0 (c 5) (c 4)

def middleUpper : ℝ := pay 4 (GConvexChord.r4-34832/30375)
  ((GConvexChord.r5-541588/385875)-(GConvexChord.r4-34832/30375)+1/22) (-1/22) 0 (c 5) (c 4)

def lowUpper : ℝ := pay 3 0 0 0 (1/108) (c 4) s

theorem high_full_weight : weighted highLo a (c 5) ≤ highKernel ∧
    highKernel ≤ weighted highHi a (c 5) := by
  have ho : a ≤ c 5 := by norm_num [a,c,truncatedSixthLowerAlpha]
  have hs : c 5 ≤ s := by norm_num [a,c,s,truncatedSixthLowerAlpha,truncatedSixthLowerSigma]
  have hi := kernel_integrable (fun v => (42823/151875)*v) le_rfl hs ho (by fun_prop)
  have hl := weighted_integrable highLo (by unfold highLo; fun_prop) le_rfl hs ho
  have hh := weighted_integrable highHi (by unfold highHi; fun_prop) le_rfl hs ho
  constructor
  · apply intervalIntegral.integral_mono_on ho hl hi
    intro t ht
    have hg := HighSharedKernelMagnitude.high_geometry ht
    have ha := SharpSingleBalance.upper_ratio_antitone (by norm_num : (0:ℝ)<5) hg.2.2.1
    have h5 := HighSharedKernelMagnitude.upper_five_sandwich.2
    have hv0 : 0 < u t := by linarith only [hg.2.2.1]
    have ha' := (div_le_iff₀ hv0).1 (ha.trans (div_le_div_of_nonneg_right h5 (by norm_num)))
    rw [HighSharedKernelMagnitude.kernel_density]
    apply mul_le_mul_of_nonneg_left _ (by linarith only [(HighSharedKernelMagnitude.high_weight ht).1])
    unfold highLo; linarith only [ha']
  · apply intervalIntegral.integral_mono_on ho hi hh
    intro t ht
    have hg := HighSharedKernelMagnitude.high_geometry ht
    rw [HighSharedKernelMagnitude.kernel_density]
    exact mul_le_mul_of_nonneg_left (HighSharedKernelMagnitude.high_pointwise hg.2.2.1 hg.2.2.2).2
      (by linarith only [(HighSharedKernelMagnitude.high_weight ht).1])

theorem window_payments : highLower ≤ highKernel ∧ highKernel ≤ highUpper ∧
    middleLower ≤ middleKernel ∧ middleKernel ≤ middleUpper ∧ lowKernel ≤ lowUpper := by
  have ehL : weighted highLo a (c 5) = highLower := by
    unfold weighted highLower
    rw [← shifted_ftc _ _ _ _ _ _ _ truncatedSixthLower_parameters.1
      (by norm_num [c,a,truncatedSixthLowerAlpha]) (by norm_num [c,a,truncatedSixthLowerAlpha])]
    apply intervalIntegral.integral_congr
    intro t ht; dsimp [highLo,shifted,poly]; ring
  have ehH : weighted highHi a (c 5) = highUpper := by
    unfold weighted highUpper
    rw [← shifted_ftc _ _ _ _ _ _ _ truncatedSixthLower_parameters.1
      (by norm_num [c,a,truncatedSixthLowerAlpha]) (by norm_num [c,a,truncatedSixthLowerAlpha])]
    apply intervalIntegral.integral_congr
    intro t ht; dsimp [highHi,shifted,poly]; ring
  have emL : weighted middleLo (c 5) (c 4) = middleLower := by
    unfold weighted middleLower
    rw [← shifted_ftc _ _ _ _ _ _ _ (by norm_num [c,a,truncatedSixthLowerAlpha])
      (by norm_num [c,a,truncatedSixthLowerAlpha]) (by norm_num [c,a,truncatedSixthLowerAlpha])]
    apply intervalIntegral.integral_congr
    intro t ht; dsimp [middleLo,shifted,poly]; ring
  have emH : weighted middleHi (c 5) (c 4) = middleUpper := by
    unfold weighted middleUpper
    rw [← shifted_ftc _ _ _ _ _ _ _ (by norm_num [c,a,truncatedSixthLowerAlpha])
      (by norm_num [c,a,truncatedSixthLowerAlpha]) (by norm_num [c,a,truncatedSixthLowerAlpha])]
    apply intervalIntegral.integral_congr
    intro t ht; dsimp [middleHi,shifted,poly]; ring
  have elH : weighted (fun v => (v-3)^3/108) (c 4) s = lowUpper := by
    unfold weighted lowUpper
    rw [← shifted_ftc _ _ _ _ _ _ _ (by norm_num [c,a,truncatedSixthLowerAlpha])
      (by norm_num [s,truncatedSixthLowerAlpha,truncatedSixthLowerSigma])
      SharedRationalEnvelope.window_order.2.1]
    apply intervalIntegral.integral_congr
    intro t ht; dsimp [shifted,poly]; ring
  have hh := high_full_weight
  have hm := JointSharedTightEnclosure.middle_full_weight_enclosure
  have hl := JointSharedTightEnclosure.low_full_weight_enclosure.2
  rw [ehL,ehH] at hh
  rw [emL,emH] at hm
  rw [elH] at hl
  exact ⟨hh.1,hh.2,hm.1,hm.2,hl⟩

def lowerEnvelope (L H : ℝ → ℝ) : ℝ :=
  489733639137290807553949/14295164351006756250000+
  (-12001466293/401953125)*H (327/200)+
  (-50995965659/1715000000)*H (527/327)+
  (-28876817/6000000)*H (727/527)+
  (-8)*H (1200/727)+
  (278805986/260465625)*L (5/4)

def upperEnvelope (L H : ℝ → ℝ) : ℝ :=
  38230927760719709892132667/1225810343098829348437500+
  (-857478224/28940625)*L (327/200)+
  (-49368190687/1528065000)*L (527/327)+
  (12434923/5400000)*H (727/527)+
  (-8)*L (1200/727)+
  (907616/3472875)*H (1127/1000)+
  (833047316/114604875)*H (5/4)+
  (2)*H (4/3)

end

end Wu2008DoubleSieve.ExactWeightTripleEnclosure

end

section

-- Source: GlobalSignedActualComparison

namespace Wu2008DoubleSieve.GlobalSignedActualComparison

open Real SharpLogRecurrence JointLogTotalComparison TotalEndpointComparison

open FixedCoefficientUpperEnclosure (a b s)

open ClassicalAnalyticLeaves

noncomputable section

def jLower (f : ℝ → ℝ) : ℝ :=
  16*(JCorrelatedResidualTight.C 1*(f ((1/3)/SharpJBalance.s)+f ((1-SharpJBalance.s)/(2/3)))+
    JCorrelatedResidualTight.R 1 3 SharpJBalance.s (1/3))+
  8*(JCorrelatedResidualTight.C (1/3)*(2*(f (4/3)+f (3/2))+f (JCubicPrimitive.crossRatio SharpJBalance.a (1/3)/4))+
    JCorrelatedResidualTight.R (1/3) 1 SharpJBalance.a (1/3))+
  8*(JCorrelatedResidualTight.C (1-2*SharpJBalance.s)*
    (f (4/3)+f (3/2)+f ((SharpJBalance.s/SharpJBalance.b)/2)+f ((1-SharpJBalance.b)/(1-SharpJBalance.s)))+
    JCorrelatedResidualTight.R (1-2*SharpJBalance.s) 1 SharpJBalance.b SharpJBalance.s)

theorem log_two : log (2:ℝ) = log (4/3)+log (3/2) := by
  rw [← log_mul (by norm_num : (4/3:ℝ) ≠ 0) (by norm_num : (3/2:ℝ) ≠ 0)]
  norm_num

theorem j_lower_identity : JFourRemainingMagnitude.jLowerReal = jLower log := by
  have hs0 : 0 < SharpJBalance.s := by norm_num [SharpJBalance.s,SeventhEighth.sigma,SeventhEighth.alpha]
  have hs1 : SharpJBalance.s < 1 := by norm_num [SharpJBalance.s,SeventhEighth.sigma,SeventhEighth.alpha]
  have hb0 : 0 < SharpJBalance.b := by norm_num [SharpJBalance.b,ninthProfileK2]
  have hb1 : SharpJBalance.b < 1 := by norm_num [SharpJBalance.b,ninthProfileK2]
  unfold JFourRemainingMagnitude.jLowerReal JCubicActualMass.fullMass
  rw [JCorrelatedResidualTight.cross_log hs0 (by norm_num : (0:ℝ)<1/3) hs1 (by norm_num),
    SharpJBalance.log_split_four (by norm_num [JCubicPrimitive.crossRatio,SharpJBalance.a,SeventhEighth.alpha] : 0 < JCubicPrimitive.crossRatio SharpJBalance.a (1/3)),
    JCorrelatedResidualTight.cross_log hb0 hs0 hb1 hs1,
    SharpJBalance.log_split_two (div_pos hs0 hb0),log_two]
  unfold jLower JCorrelatedResidualTight.C JCorrelatedResidualTight.R
  norm_num
  ring

def base (f : ℝ → ℝ) : ℝ :=
  32*(f (3/2)-lowerLog (3/2))+16*(f (26/25)-lowerLog (26/25))+8/12500

def mainLogs (f : ℝ → ℝ) : ℝ :=
  c2*(f (4/3)+f (3/2))-c43*f (4/3)+c54*f (5/4)-cH*f rH+
  cD*f (b/a)+4*(Phase25.kx*f Phase25.ratioz+
  Phase25.qb1*f (Phase25.ratiob/Phase25.ratioz)-
  Phase25.qm1*f (Phase25.ratioz/Phase25.ratiom)+
  Phase25.qp1*f (Phase25.ratiop/Phase25.ratioz))

def packet (f : ℝ → ℝ) : ℝ :=
  mainLogs f+quad*(f (b/a)-FifthClassicalShape.ell)^2+
  base f+ExactWeightTripleEnclosure.upperEnvelope f f+
  UnroundedPayments.weightedJUpper-SignedTotalCorrelation.jTwo*(upperLog 2-(f (4/3)+f (3/2)))-jLower f+
  2*(FifthLogTotalMagnitude.cap/a)*(f (b/a))^2-
  (2*SharpMassBalance.fifthDensity*(f (b/a))^2+
    4*FifthClassicalShape.k*(b*(f (b/a))^2-(b-a)*f (b/a)))

def collected (L H : ℝ → ℝ) : ℝ :=
  (-16048621261886/189276975423)*L (4/3)+
  (32773647822399025736000/270937759807703592009)*H (3/2)+
  (943083088/114604875)*H (5/4)+
  (-2026091339037811711/77297510682000000)*L (727/527)+
  (12963658609426086898463268417154149083835937/982672734630224359211166378158240922977124)*H (1327/824)+
  (12963658609426086898463268417154149083835937/982672734630224359211166378158240922977124)*H (116081/103506)+
  (45711723750549248/1247524545012993)*H (6466668/6152293)+
  (-23526084706383522589366104523783786496/3729428911866529810567814389353)*L (4315543337/4281905212)+
  (47281093382566382680686050047210345/20476837392276624656401340676)*H (3728148112/3694509987)+
  (16)*H (26/25)+
  (-857478224/28940625)*L (327/200)+
  (-49368190687/1528065000)*L (527/327)+
  (-8)*L (1200/727)+
  (907616/3472875)*H (1127/1000)+
  (-128/3)*L (2654/2181)+
  (-128/3)*L (5781/5308)+
  (-448/81)*L (1227/800)+
  (-18056918400/2336752783)*L (74881/66350)+
  (-18056918400/2336752783)*L (240187/198481)+
  (6140336124508242059/827319551135595000)*(H (1327/824))^2

def lowerPacket (f : ℝ → ℝ) : ℝ :=
  mainLogs f+quad*(f (b/a)-FifthClassicalShape.ell)^2+
  ExactWeightTripleEnclosure.lowerEnvelope f f+JointJLossStrength.fixedRecovery+
  2*(FifthLogTotalMagnitude.f0/a)*(f (b/a))^2+
  4*(FifthLogTotalMagnitude.slope/a^2)*(b*(f (b/a))^2-(b-a)*f (b/a))-
  (2*SharpMassBalance.fifthDensity*(f (b/a))^2+
    4*FifthClassicalShape.k*(b*(f (b/a))^2-(b-a)*f (b/a)))+
  FourActualCapRecovery.recovery

def lowerCollected (L H : ℝ → ℝ) : ℝ :=
  (-1455039607096/16731295047)*H (4/3)+
  (2126444395638171118684/23949767733688448001)*L (3/2)+
  (19588418/9646875)*L (5/4)+
  (-3577926257123/107357653725)*H (727/527)+
  (365398004238584479892646492386144279429431651602901425776353420683374723/28866867222069965312816790192096006285293922566262394302161692882477740)*L (1327/824)+
  (12963658609426086898463268417154149083835937/982672734630224359211166378158240922977124)*L (116081/103506)+
  (45711723750549248/1247524545012993)*L (6466668/6152293)+
  (-23526084706383522589366104523783786496/3729428911866529810567814389353)*H (4315543337/4281905212)+
  (47281093382566382680686050047210345/20476837392276624656401340676)*L (3728148112/3694509987)+
  (-12001466293/401953125)*H (327/200)+
  (-50995965659/1715000000)*H (527/327)+
  (-8)*H (1200/727)+
  (18196664416486466956587538550816/2203190304725340227508009122625)*(L (1327/824))^2

def lowerRational : ℝ := rationalTotal+
  (lowerPacket (fun _ => 0)+lowerCollected lowerLog V-logPayment-JointJLossStrength.fixedRecovery)/4+
  3/10000

end

end Wu2008DoubleSieve.GlobalSignedActualComparison

end

section

-- Source: SixthReciprocalTightPayment

namespace Wu2008DoubleSieve.SixthReciprocalTightPayment

open Real Set MeasureTheory SharpLogRecurrence JointLogTotalComparison TotalEndpointComparison

open ClassicalLossBottleneck ClassicalAnalyticLeaves SharpMassBalance

open PositiveSixthFTC DynamicSixthEnvelope

open scoped Interval

noncomputable section

def chord (l u t : ℝ) : ℝ := (l+u-t)/(l*u)

theorem reciprocal_chord {l u t : ℝ} (hl : 0 < l) (ht : l ≤ t) (hu : t ≤ u) :
    1/t ≤ chord l u t := by
  have ht0 : 0 < t := hl.trans_le ht
  have hu0 : 0 < u := ht0.trans_le hu
  unfold chord
  apply (div_le_div_iff₀ ht0 (mul_pos hl hu0)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu)]

def X (x : ℝ) : ℝ := chord a b x

def Y (y : ℝ) : ℝ := chord b (lam-a) y

def Z (z : ℝ) : ℝ := chord (2*a) (1/2-a-b) z

def C (c : ℝ) : ℝ := chord (1/2-b) (1/2-a) c

def first (x y : ℝ) : ℝ :=
  (lam-x-y)^3/(464*a^3)*X x*Y y*Z (1/2-x-y)

def second (x : ℝ) : ℝ :=
  ((1/(2*a)^3+1/b^3)/464)*(lam-b-x)^3*
  ((2/3)*(1/2-x-2*a)*((1/2-x-2*a)^2+3*(1/2-x)^2))*C (1/2-x)^4*X x

def outerPrimitive (x : ℝ) : ℝ :=
    (53587965199753646917828847608658921124561209160577358092474149563/21756071591248487786527293101162588076012878841720080000000000000)*x^1+
    (-178371813389156660193735940792715704602763529676366855114517/10932285293582293178348428524416576905918215500000000000000)*x^2+
    (3466941546482495858095441393073281913937610667953303528149083/364349095247905424344866314936584423693397889000000000000000)*x^3+
    (13029482275198663317133917206748829861268433770091148415717/36608801331113330755575615668081831066907600000000000000)*x^4+
    (-1175510121144905745223308345256539715207226716979575151/803523562114266008199580387941597538800000000000000)*x^5+
    (651332936380478092343781390758932553786527720723/678325862168338637073168451139400000000000000)*x^6+
    (232505738855053616617934601599446841458748251/62724776687362479843230190750000000000000)*x^7+
    (622668902284487155388851575568427122899456929/215056377213814216605360654000000000000000)*x^8+
    (-186840760723608454403984041119557/6422505098329083090600000000)*x^9+
    (6251287353713922706560938509/718208210136997125000000)*x^10+
    (763974865440727416292201325383/11150182462376880365625000)*x^11+
    (-142846578089335244851209807598733/2140835032776361030200000000)*x^12

def payment : ℝ := 4*(outerPrimitive b-outerPrimitive a)

theorem payment_rational : payment = (2928924908403303183348338037815541770827056963258188853285849551823941510137/53755391426465427771763631972728312678571978758655629987351184793600000000000) := by
  norm_num [payment,outerPrimitive,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta]

theorem payment_bounds : (54486/1000000:ℝ) < payment ∧ payment < 54487/1000000 := by
  rw [payment_rational]
  norm_num

open GlobalSignedActualComparison

end

end Wu2008DoubleSieve.SixthReciprocalTightPayment

end

section

-- Source: GlobalLogRelationPayment

namespace Wu2008DoubleSieve.GlobalLogRelationPayment

open Real SharpLogRecurrence JointLogTotalComparison TotalEndpointComparison



noncomputable section

def zeroRelation (f : ℝ → ℝ) : ℝ :=
  f (327/200)+f (527/327)+f (727/527)+f (1200/727)-3*f (3/2)-2*f (4/3)

def repaid (L H : ℝ → ℝ) : ℝ :=
  (-266739877032261626921/1785355070677447500)*L (4/3)+
  (358245804565677612772391597/14901576789423697560495000)*H (3/2)+
  (943083088/114604875)*H (5/4)+
  (15549918691125832337/2550817852506000000)*H (727/527)+
  (12963658609426086898463268417154149083835937/982672734630224359211166378158240922977124)*H (1327/824)+
  (12963658609426086898463268417154149083835937/982672734630224359211166378158240922977124)*H (116081/103506)+
  (45711723750549248/1247524545012993)*H (6466668/6152293)+
  (-23526084706383522589366104523783786496/3729428911866529810567814389353)*L (4315543337/4281905212)+
  (47281093382566382680686050047210345/20476837392276624656401340676)*H (3728148112/3694509987)+
  (16/1)*H (26/25)+
  (20466702299/7640325000)*H (327/200)+
  (0/1)*H (527/327)+
  (37143670687/1528065000)*H (1200/727)+
  (907616/3472875)*H (1127/1000)+
  (-128/3)*L (2654/2181)+
  (-128/3)*L (5781/5308)+
  (-448/81)*L (1227/800)+
  (-18056918400/2336752783)*L (74881/66350)+
  (-18056918400/2336752783)*L (240187/198481)+
  (6140336124508242059/827319551135595000)*(H (1327/824))^2

def lowerShift : ℝ := 2126444395638171118684/71849303201065344003

def lowerRepaid (L H : ℝ → ℝ) : ℝ :=
  (-10501274323067239070672/71849303201065344003)*H (4/3)+
  (0/1)*L (3/2)+
  (19588418/9646875)*L (5/4)+
  (-6702229973379020402681/1796232580026633600075)*H (727/527)+
  (365398004238584479892646492386144279429431651602901425776353420683374723/28866867222069965312816790192096006285293922566262394302161692882477740)*L (1327/824)+
  (12963658609426086898463268417154149083835937/982672734630224359211166378158240922977124)*L (116081/103506)+
  (45711723750549248/1247524545012993)*L (6466668/6152293)+
  (-23526084706383522589366104523783786496/3729428911866529810567814389353)*H (4315543337/4281905212)+
  (47281093382566382680686050047210345/20476837392276624656401340676)*L (3728148112/3694509987)+
  (-7352789676990745678012151/28066134062916150001171875)*H (327/200)+
  (-50065481472721826381777239/359246516005326720015000000)*H (527/327)+
  (1551649970029648366660/71849303201065344003)*L (1200/727)+
  (18196664416486466956587538550816/2203190304725340227508009122625)*(L (1327/824))^2

def lowerGain : ℝ := (lowerRepaid lowerLog V-GlobalSignedActualComparison.lowerCollected lowerLog V)/4

def lowerRational : ℝ := GlobalSignedActualComparison.lowerRational+lowerGain

end

end Wu2008DoubleSieve.GlobalLogRelationPayment

end

section

-- Source: Wu04FullPsiCostCertificate

namespace Wu04FullPsiCostCertificate

open Wu2008DoubleSieve SharpLogRecurrence JointLogTotalComparison

open SecondFunctionalParameters Wu04FullPsiMass

noncomputable section

def lx : ℝ := lowerLog (454/353)

def ux : ℝ := V (454/353)

def ly : ℝ := lowerLog (353/290)

def uy : ℝ := V (353/290)

def lz : ℝ := lowerLog (145/122)

def uz : ℝ := V (145/122)

def lw : ℝ := lowerLog (61/55)

def uw : ℝ := V (61/55)

theorem first_log_bounds :
    lx ≤ x row1 ∧ x row1 ≤ ux ∧ ly ≤ y row1 ∧ y row1 ≤ uy ∧
    lz ≤ z row1 ∧ z row1 ≤ uz ∧ lw ≤ w row1 ∧ w row1 ≤ uw := by
  have hx := And.intro (log_lower (by norm_num : (1:ℝ)≤454/353)) (log_le_V (by norm_num : (1:ℝ)≤454/353))
  have hy := And.intro (log_lower (by norm_num : (1:ℝ)≤353/290)) (log_le_V (by norm_num : (1:ℝ)≤353/290))
  have hz := And.intro (log_lower (by norm_num : (1:ℝ)≤145/122)) (log_le_V (by norm_num : (1:ℝ)≤145/122))
  have hw := And.intro (log_lower (by norm_num : (1:ℝ)≤61/55)) (log_le_V (by norm_num : (1:ℝ)≤61/55))
  norm_num [x,y,z,w,row1] at *
  exact ⟨hx.1,hx.2,hy.1,hy.2,hz.1,hz.2,hw.1,hw.2⟩

def tripleCap : ℝ :=
  (353/100-290/100+2*(244/100))*uy +
  (2*(353/100)-290/100+244/100)*uz + (454/100-290/100)*uw -
  (244/100)*ly*lw + (353/100)*ux*uz + (220/100-290/100)*lx -
  2*(353/100-244/100)

def fourCap : ℝ :=
  (290/100+2*(244/100))*uz + (290/100-244/100)*uw -
  (244/100)*lz*lw + (220/100/2)*uz^2 - 3*(290/100-244/100) +
  (244/100+220/100)*uy*uw - 2*(244/100-220/100)*ly

def costCap : ℝ := (4/7)*tripleCap + fourCap + 207/8318750

end

end Wu04FullPsiCostCertificate

end

section

-- Source: Wu04FullPsiLower

namespace Wu04FullPsiLower

open Wu2008DoubleSieve ActualNineFeedback NodeExtension

open SecondFunctionalParameters SecondFunctionalPositive

open Wu08OriginalPsiRecovery Wu04FullPsiSharp

open Wu04FullPsiMass Wu04FullPsiCostCertificate SharpLogRecurrence JointLogTotalComparison

noncomputable section

theorem first_small_L_bound :
    Wu04FullPsiClassical.lSmallUpper row1.kappa2 ≤ -2*lowerLog (20/19)+V (10/9) := by
  have h1 := log_lower (by norm_num : (1:ℝ)≤20/19)
  have h2 := log_le_V (by norm_num : (1:ℝ)≤10/9)
  have hi : Real.log ((19:ℝ)/20) = -Real.log (20/19) := by
    rw [show (19:ℝ)/20=(20/19)⁻¹ by norm_num, Real.log_inv]
  have hj : Real.log ((9:ℝ)/10) = -Real.log (10/9) := by
    rw [show (9:ℝ)/10=(10/9)⁻¹ by norm_num, Real.log_inv]
  norm_num [Wu04FullPsiClassical.lSmallUpper,row1]
  rw [hi,hj]
  linarith only [h1,h2]

end

end Wu04FullPsiLower

end
