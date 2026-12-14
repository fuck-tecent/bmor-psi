import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart095

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: Wu04MainCost

namespace Wu04MainCost

open Wu2008DoubleSieve Wu04MainTail Set MeasureTheory

open SecondFunctionalParameters SecondFunctionalPositive SecondFunctionalFourSevenths

open SecondFunctionalGeometricMass SecondFunctionalJointTail

open scoped BigOperators

noncomputable section

theorem first_lower_gate (j : Fin 6) {t : Fin 3 → ℝ}
    (ht : t ∈ LowerTripleContinuous.D (1/row1.S) (1/row1.kappa1)
      (1/row1.kappa2) (1/row1.kappa3) (1/row1.s) j) :
    t 0 + (1+1/cap)*t 1 + t 2 ≤ 2 := by
  have hall : ∀ j : Fin 6, t ∈ LowerTripleContinuous.D (1/row1.S) (1/row1.kappa1)
      (1/row1.kappa2) (1/row1.kappa3) (1/row1.s) j →
      t 0 + (1+1/cap)*t 1 + t 2 ≤ 2 := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
      LowerTripleContinuous.D, LowerTripleGrouped.bands,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    repeat' constructor
    all_goals rintro ⟨_, ht0, _, ht1, _, ht2, _, _⟩
    all_goals norm_num only [row1,cap] at *
    all_goals linarith
  exact hall j ht

theorem first_lower_mass (j : Fin 6) {phi : ℝ} (hphi : 2 ≤ phi) :
    LowerTripleContinuous.K (1/row1.S) (1/row1.kappa1) (1/row1.kappa2)
      (1/row1.kappa3) (1/row1.s) j phi ≤ cap * lowerMass row1 j := by
  have hsub := LowerTripleContinuous.D_subset_cube (original_compact 0) j
  have hw := geometricWeight_integrable 1 hsub
  have hk := LowerTripleContinuous.K_integrable (original_compact 0) j phi
  change (∫ t in _, LowerTripleContinuous.G phi t * continuousDensity t) ≤
    cap * ∫ t in _, geometricWeight 1 t
  rw [← integral_const_mul]
  apply setIntegral_mono_on hk (hw.const_mul _) (LowerTripleContinuous.D_measurable _ _ _ _ _ j)
  intro t ht
  have hc := hsub ht
  rw [LowerTripleContinuous.G_cube_literal hphi hc]
  have hp : 0 < t 1 := by linarith [(hc 1 (mem_univ 1)).1]
  have hg := first_lower_gate j ht
  have hu : 1 ≤ cap*((phi-(t 0+t 1+t 2))/t 1) := by
    have harg : 1/cap ≤ (phi-(t 0+t 1+t 2))/t 1 := by
      apply (le_div_iff₀ hp).2
      linarith only [hg,hphi]
    have hh := mul_le_mul_of_nonneg_left harg (by norm_num [cap] : 0 ≤ cap)
    norm_num [cap] at hh ⊢
    exact hh
  have hb := Wu04MainTail.buchstab_le hu
  have hd := continuousDensity_nonneg hc
  calc
    _ ≤ (cap/t 1)*continuousDensity t :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb hp.le) hd
    _ = _ := by unfold geometricWeight; ring

theorem omega_kernel {phi a b c : ℝ} (hphi : 2 ≤ phi)
    (ha : a ≤ 25/61) (hb : b ≤ 25/61) (hc : c ≤ 25/61)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) :
    omega3XIntegralKernel phi a b c ≤ cap*(1/(a*b^2*c)) := by
  have hg : a+(1+1/cap)*b+c ≤ 2 := by norm_num [cap] at *; linarith
  have harg : 1/cap ≤ (phi-a-b-c)/b := by
    apply (le_div_iff₀ hb0).2
    linarith only [hg,hphi]
  have hu := mul_le_mul_of_nonneg_left harg (by norm_num [cap] : 0 ≤ cap)
  norm_num [cap] at hu
  have h := Wu04MainTail.buchstab_le hu
  unfold omega3XIntegralKernel
  calc
    _ ≤ cap/(a*b^2*c) := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by ring

theorem first_omega {phi : ℝ} (hphi : 2 ≤ phi) :
    omega3XIntegral row1.kappa3 row1.kappa1 phi ≤
      cap * Elementary.elementaryMomentOne 1 (1/row1.kappa1) (1/row1.kappa3) := by
  let lo : ℝ := 1/row1.kappa1
  let hi : ℝ := 1/row1.kappa3
  have hl : (1/10:ℝ) ≤ lo := by norm_num [lo,row1]
  have hl0 : (0:ℝ) < lo := by norm_num [lo,row1]
  have hlh : lo ≤ hi := by norm_num [lo,hi,row1]
  have hh : hi = 25/61 := by norm_num [hi,row1]
  have hinner (a : ℝ) (ha : a ∈ Icc lo hi) (b : ℝ) (hb : b ∈ Icc a hi) :
      (∫ c in b..hi, omega3XIntegralKernel phi a b c) ≤
        cap*(∫ c in b..hi, (1:ℝ)/(a*b^2*c)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hb.2
      (omega3XIntegralKernel_intervalIntegrable (hl.trans ha.1)
        ((hl.trans ha.1).trans hb.1) hb.2)
      ((Omega3ElementaryRegularity.kernel_integrable (hl.trans ha.1)
        ((hl.trans ha.1).trans hb.1) hb.2).const_mul _)
    intro c hc
    exact omega_kernel hphi (hh ▸ ha.2) (hh ▸ hb.2) (hh ▸ hc.2)
      (hl0.trans_le ha.1) ((hl0.trans_le ha.1).trans_le hb.1)
      (((hl0.trans_le ha.1).trans_le hb.1).trans_le hc.1)
  have hmiddle (a : ℝ) (ha : a ∈ Icc lo hi) :
      (∫ b in a..hi, ∫ c in b..hi, omega3XIntegralKernel phi a b c) ≤
        cap*(∫ b in a..hi, ∫ c in b..hi, (1:ℝ)/(a*b^2*c)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ha.2
      (omega3XIntegral_inner_intervalIntegrable (hl.trans ha.1) ha.2)
      ((Omega3ElementaryRegularity.inner_integrable (hl.trans ha.1) ha.2).const_mul _)
      (hinner a ha)
  calc
    _ ≤ cap*(∫ a in lo..hi, ∫ b in a..hi, ∫ c in b..hi, (1:ℝ)/(a*b^2*c)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hlh
        (omega3XIntegral_middle_intervalIntegrable hl hlh)
        ((Omega3ElementaryRegularity.middle_integrable hl hlh).const_mul _) hmiddle
    _ = _ := by rw [Omega3ElementaryMass.nested_eq_elementary hl0 hlh]

end

end Wu04MainCost

end

section

-- Source: Wu04MainProducer

namespace Wu04MainProducer

open Wu2008DoubleSieve Wu04MainTail Wu04MainCost Wu04FullPsiMass

open SecondFunctionalParameters SecondFunctionalPositive SecondFunctionalFourSevenths

open SecondFunctionalGeometricMass SecondFunctionalGeometricMass.Elementary SecondFunctionalJointTail

open ActualNineFeedback NodeExtension Wu04CoupledCostProducer Wu08OriginalPsiRecovery

open Wu04FullPsiCostCertificate SharpLogRecurrence JointLogTotalComparison

open scoped BigOperators

noncomputable section

theorem triple_mass_eq (p : SecondFunctionalParameters) (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) :
    elementaryMomentOne 1 (1/p.kappa1) (1/p.kappa3) +
      (∑ j : Fin 6, lowerMass p j) = triplePolynomial p := by
  obtain ⟨ha,hab,hbc,hce,hef,_hf⟩ := LowerTripleContinuous.mother_compact_parameters p hp hs
  have ha0 : 0 < 1/p.S := by linarith
  have hb0 := ha0.trans_le hab
  have hc0 := hb0.trans_le hbc
  have he0 := hc0.trans_le hce
  have hf0 := he0.trans_le hef
  have hyz := adjacent_log_join hb0 hc0 he0
  have hzw := adjacent_log_join hc0 he0 hf0
  rw [lowerMass_sum_eq_elementary p hp hs]
  unfold elementaryLowerMass
  dsimp only
  unfold elementaryMomentOne elementaryMomentZero
  rw [hyz,hzw]
  simp only [momentPolynomial,Nat.factorial,Nat.cast_one,one_div_one_div]
  unfold lowerThreeLog lowerFiveLog triplePolynomial x y z w
  rw [hzw]
  simp only [one_div,div_inv_eq_mul]
  ring

def omegaCap : ℝ := cap * elementaryMomentOne 1 (1/row1.kappa1) (1/row1.kappa3)

def jointCap : ℝ := cap * (∑ j : Fin 6, lowerMass row1 j) +
  (∑ j : Fin 4, fourMass row1 j) + Wu04HighCoupledSupport.U20 row1

def completeCap : ℝ := cap*triplePolynomial row1 + fourPolynomial row1 + Wu04HighCoupledSupport.U20 row1

theorem complete_cap_identity : omegaCap+jointCap = completeCap := by
  have ht := triple_mass_eq row1 (original_mother 0) (original_s_ge_two 0)
  have he := full_cost_polynomial row1 (original_mother 0) (original_s_ge_two 0)
  unfold Omega3ElementaryFeedback.omegaCost kernelCap fullCostPolynomial at he
  unfold omegaCap jointCap completeCap cap
  nlinarith only [ht,he]

end

end Wu04MainProducer

end

section

-- Source: Wu04MainClassical

namespace Wu04MainClassical

open Wu2008DoubleSieve Real Set MeasureTheory SharpLogRecurrence JointLogTotalComparison

noncomputable section

def a (B A : ℝ) : ℝ := A*(1-1/B)-1

def b (B A : ℝ) : ℝ := a B A-1

def d (B A : ℝ) : ℝ := A+b B A

def c (B A : ℝ) : ℝ := 8/3-8*a B A/b B A+8*(a B A)^2/(b B A)^2-16*(a B A)^3/(3*(b B A)^3)

def e (B A : ℝ) : ℝ := 8/3-8*a B A/d B A+8*(a B A)^2/(d B A)^2-16*(a B A)^3/(3*(d B A)^3)

def h2 (B A : ℝ) : ℝ := 8*(a B A)^2*(1/d B A-1/b B A)-
  16/3*(a B A)^3*(1/(d B A)^2-1/(b B A)^2)

def h3 (B A : ℝ) : ℝ := -16/3*(a B A)^3*(1/d B A-1/b B A)

def prim (B A t : ℝ) : ℝ := (c B A+log (a B A))*log t -
  (e B A+log (a B A))*log (1-t)+(e B A-c B A)*log (A*t+b B A)-
  h2 B A/(A*t+b B A)-h3 B A/(2*(A*t+b B A)^2)

def density (B A t : ℝ) : ℝ :=
  (log (a B A)+lowerLog ((A*t-1)/a B A))/(t*(1-t))

theorem prim_deriv {A B t : ℝ} (hA : 0 < A) (ha : 1 < a B A)
    (ht : 0 < t) (ht1 : t < 1) : HasDerivAt (prim B A) (density B A t) t := by
  have hb : 0 < b B A := by unfold b; linarith
  have hd : 0 < d B A := by unfold d; positivity
  have hy : A*t+b B A ≠ 0 := by positivity
  have ht' : 1-t ≠ 0 := by linarith
  have hyder := ((hasDerivAt_id t).const_mul A).add_const (b B A)
  have hh := (((((hasDerivAt_log ht.ne').const_mul (c B A+log (a B A))).sub
    ((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).log ht').const_mul (e B A+log (a B A)))).add
    ((hyder.log hy).const_mul (e B A-c B A))).sub
    ((hasDerivAt_const t (h2 B A)).div hyder hy)).sub
    ((hasDerivAt_const t (h3 B A)).div ((hyder.pow 2).const_mul 2)
      (by simpa using mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (pow_ne_zero 2 hy)))
  convert hh using 1 <;> try rfl
  · dsimp [density,lowerLog]
    have ha0 : a B A ≠ 0 := by linarith
    have hb0 := hb.ne'
    have hd0 := hd.ne'
    have hab : A*t-1+a B A = A*t+b B A := by unfold b; ring
    have hq : ((A*t-1)/a B A-1)/((A*t-1)/a B A+1) =
        (A*t-1-a B A)/(A*t+b B A) := by
      have hy' : A*t-1+a B A ≠ 0 := by rw [hab]; exact hy
      field_simp [ha0,hy,hy']
      dsimp [b]
      ring
    rw [hq]
    dsimp [c,e,h2,h3]
    field_simp [ha0,ht.ne',ht',hy,hb0,hd0]
    dsimp [d,b]
    ring

def lowerJ (B A : ℝ) : ℝ := prim B A (1-1/A)-prim B A (1-1/B)

theorem lower_j {A B : ℝ} (hB : 2 < B) (hBA : B ≤ A) (ha : 1 < a B A) :
    lowerJ B A ≤ fourthRowClassicalJ B A := by
  have hA : 0 < A := (show (0:ℝ)<B by linarith).trans_le hBA
  have hab : 1-1/B ≤ 1-1/A := sub_le_sub_left (one_div_le_one_div_of_le (by linarith) hBA) 1
  have hl : 0 < 1-1/B := by
    apply sub_pos.mpr
    simpa only [one_div_one] using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) (by linarith : (1:ℝ)<B)
  have hu : 1-1/A < 1 := sub_lt_self 1 (one_div_pos.mpr hA)
  have ha0 : 0 < a B A := by linarith
  have hp (t : ℝ) (ht : t ∈ Icc (1-1/B) (1-1/A)) :
      0 < t ∧ t < 1 ∧ 1 ≤ (A*t-1)/a B A := by
    refine ⟨hl.trans_le ht.1,ht.2.trans_lt hu,?_⟩
    apply (one_le_div ha0).2
    unfold a
    nlinarith [ht.1]
  have hc : ContinuousOn (density B A) (Icc (1-1/B) (1-1/A)) := by
    have harg : Continuous (fun t : ℝ => (A*t-1)/a B A) :=
      ((continuous_id.const_mul A).sub continuous_const).div_const _
    have hquot : ContinuousOn (fun t => (((A*t-1)/a B A)-1)/(((A*t-1)/a B A)+1))
        (Icc (1-1/B) (1-1/A)) :=
      (harg.continuousOn.sub continuousOn_const).div
        (harg.continuousOn.add continuousOn_const) (fun t ht => by
          change (A*t-1)/a B A+1 ≠ 0
          linarith [(hp t ht).2.2])
    have hd : Continuous (fun t : ℝ => t*(1-t)) :=
      continuous_id.mul (continuous_const.sub continuous_id)
    unfold density lowerLog
    exact (continuousOn_const.add ((hquot.const_mul 2).add
      (((hquot.pow 3).const_mul 2).div_const 3))).div hd.continuousOn (fun t ht =>
      mul_ne_zero (hp t ht).1.ne' (by linarith [(hp t ht).2.1]))
  have hi := hc.intervalIntegrable_of_Icc (μ:=volume) hab
  have he : (∫ t in (1-1/B)..(1-1/A),density B A t) = lowerJ B A := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=prim B A)
    · intro t ht
      rw [uIcc_of_le hab] at ht
      exact prim_deriv hA ha (hp t ht).1 (hp t ht).2.1
    · exact hi
  rw [← he]
  apply intervalIntegral.integral_mono_on hab hi (fourthRowClassical_J_integrable hBA hB)
  intro t ht
  have hz : 0 < A*t-1 := by
    have hh := (one_le_div ha0).1 (hp t ht).2.2
    linarith
  have hlog := log_lower (hp t ht).2.2
  rw [log_div hz.ne' ha0.ne'] at hlog
  unfold density
  exact div_le_div_of_nonneg_right (by linarith only [hlog])
    (mul_nonneg (hp t ht).1.le (by linarith [(hp t ht).2.1]))

def lowerLPrim (t : ℝ) : ℝ := (8/3)*log t+8/t-4/t^2+16/(9*t^3)

theorem lowerLPrim_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt lowerLPrim (lowerLog (t-1)/t) t := by
  have hh := ((((hasDerivAt_log ht.ne').const_mul (8/3)).add
    ((hasDerivAt_const t (8:ℝ)).div (hasDerivAt_id t) ht.ne')).sub
    ((hasDerivAt_const t (4:ℝ)).div ((hasDerivAt_id t).pow 2) (pow_ne_zero _ ht.ne'))).add
    ((hasDerivAt_const t (16:ℝ)).div (((hasDerivAt_id t).pow 3).const_mul 9)
      (by simpa using mul_ne_zero (by norm_num : (9:ℝ) ≠ 0) (pow_ne_zero 3 ht.ne')))
  convert hh using 1 <;> first | rfl | (dsimp [lowerLog]; field_simp [ht.ne']; ring)

def vPrim (t : ℝ) : ℝ := (3*upperPrimitive t+2*lowerLPrim t)/5

theorem vPrim_deriv {t : ℝ} (ht : 2 ≤ t) : HasDerivAt vPrim (V (t-1)/t) t := by
  have hh := (((upperPrimitive_derivative ht).const_mul 3).add
    ((lowerLPrim_deriv (by linarith : 0<t)).const_mul 2)).div_const 5
  convert hh using 1 <;> first | rfl | (unfold V; ring)

def upperL (A : ℝ) : ℝ := vPrim (A-1)-vPrim 2

theorem upper_l {A : ℝ} (hA : 3 ≤ A) : fourthRowClassicalL A ≤ upperL A := by
  have hab : 2 ≤ A-1 := by linarith
  have hc : ContinuousOn (fun t => V (t-1)/t) (Icc 2 (A-1)) := by
    intro t ht
    have hp : 0<t := by linarith [ht.1]
    have hq : 0<t-1 := by linarith [ht.1]
    apply ContinuousAt.continuousWithinAt
    unfold V lowerLog upperLog
    fun_prop (disch := positivity)
  have hi := hc.intervalIntegrable_of_Icc (μ:=volume) hab
  have he : (∫ t in (2:ℝ)..(A-1), V (t-1)/t) = upperL A := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=vPrim)
    · intro t ht
      rw [uIcc_of_le hab] at ht
      exact vPrim_deriv ht.1
    · exact hi
  rw [← he]
  apply intervalIntegral.integral_mono_on hab (fourthRowClassical_L_integrable (by linarith)) hi
  intro t ht
  exact div_le_div_of_nonneg_right (log_le_V (by linarith [ht.1])) (by linarith [ht.1])

end

end Wu04MainClassical

end

section

-- Source: Wu04MainCollection

namespace Wu04MainCollection

open Wu2008DoubleSieve Real Set MeasureTheory SharpLogRecurrence JointLogTotalComparison

open Wu04MainClassical

noncomputable section

def yl (B A : ℝ) : ℝ := A*(1-1/B)+b B A

def yu (B A : ℝ) : ℝ := A*(1-1/A)+b B A

def ratio (B A : ℝ) : ℝ := (1-1/A)*yl B A/((1-1/B)*yu B A)

def rest (B A : ℝ) : ℝ := -h2 B A*(1/yu B A-1/yl B A)-
  h3 B A/2*(1/(yu B A)^2-1/(yl B A)^2)

def collectedJ (B A : ℝ) : ℝ := c B A*log (ratio B A)+
  Wu04MainClassical.e B A*(log (yu B A/yl B A)+log (A/B))+
  log (a B A)*log ((A-1)/(B-1))+rest B A

theorem collect_j {B A : ℝ} (hB : 2 < B) (hBA : B ≤ A) (ha : 1 < a B A) :
    lowerJ B A = collectedJ B A := by
  have hB0 : 0<B := by linarith
  have hA0 : 0<A := hB0.trans_le hBA
  have htB : 0<1-1/B := by
    apply sub_pos.mpr
    simpa only [one_div_one] using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) (by linarith : (1:ℝ)<B)
  have htA : 0<1-1/A := by
    apply sub_pos.mpr
    simpa only [one_div_one] using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) (by linarith : (1:ℝ)<A)
  have hyL : 0<yl B A := by unfold yl b; nlinarith
  have hyU : 0<yu B A := by unfold yu b; nlinarith
  have hAB : log (A/B) = log (1-(1-1/B))-log (1-(1-1/A)) := by
    rw [show 1-(1-1/B)=1/B by ring,show 1-(1-1/A)=1/A by ring,
      log_div hA0.ne' hB0.ne']
    simp only [one_div,log_inv]
    ring
  have hAm : 0<A-1 := by linarith
  have hBm : 0<B-1 := by linarith
  have heA : A*(1-1/A)=A-1 := by field_simp
  have heB : B*(1-1/B)=B-1 := by field_simp
  have hAlog := log_mul hA0.ne' htA.ne'
  have hBlog := log_mul hB0.ne' htB.ne'
  rw [heA] at hAlog
  rw [heB] at hBlog
  have hM : log ((A-1)/(B-1)) = log (1-1/A)-log (1-1/B)+log (A/B) := by
    rw [log_div hAm.ne' hBm.ne',log_div hA0.ne' hB0.ne',hAlog,hBlog]
    ring
  unfold collectedJ ratio
  rw [log_div (mul_pos htA hyL).ne' (mul_pos htB hyU).ne',
    log_mul htA.ne' hyL.ne',log_mul htB.ne' hyU.ne',log_div hyU.ne' hyL.ne',hM,hAB]
  unfold lowerJ prim rest yl yu
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def pay (xs : List ℝ) : ℝ := (xs.map lowerLog).sum

theorem lower_product (xs : List ℝ) (hx : ∀ x ∈ xs, (1:ℝ) ≤ x) :
    0 ≤ pay xs ∧ pay xs ≤ log xs.prod := by
  induction xs with
  | nil => simp [pay]
  | cons x xs ih =>
    have hxx := hx x (by simp)
    have hxs : ∀ t ∈ xs, (1:ℝ)≤t := fun t ht => hx t (by simp [ht])
    obtain ⟨hp,hp'⟩ := ih hxs
    have hprod : 0<xs.prod := List.prod_pos (fun t ht => lt_of_lt_of_le (by norm_num) (hxs t ht))
    have hx0 : 0<x := by linarith
    have hl : 0≤lowerLog x := by unfold lowerLog; positivity
    have hu := log_lower hxx
    simp only [pay,List.map_cons,List.sum_cons,List.prod_cons]
    rw [log_mul hx0.ne' hprod.ne']
    change 0≤lowerLog x+pay xs ∧ lowerLog x+pay xs ≤ log x+log xs.prod
    constructor <;> linarith only [hp,hp',hl,hu]

def upperPay (xs : List ℝ) : ℝ := (xs.map V).sum

theorem upper_product (xs : List ℝ) (hx : ∀ x ∈ xs, (1:ℝ) ≤ x) : log xs.prod ≤ upperPay xs := by
  induction xs with
  | nil => simp [upperPay]
  | cons x xs ih =>
    have hxx := hx x (by simp)
    have hxs : ∀ t ∈ xs, (1:ℝ)≤t := fun t ht => hx t (by simp [ht])
    have hprod : 0<xs.prod := List.prod_pos (fun t ht => lt_of_lt_of_le (by norm_num) (hxs t ht))
    have hx0 : 0<x := by linarith
    simp only [upperPay,List.map_cons,List.sum_cons,List.prod_cons]
    rw [log_mul hx0.ne' hprod.ne']
    exact add_le_add (log_le_V hxx) (ih hxs)

def paidJ (B A p q : ℝ) : ℝ := c B A*V (ratio B A)+
  Wu04MainClassical.e B A*(lowerLog (yu B A/yl B A)+p)+lowerLog (a B A)*q+rest B A

theorem paid_j {B A p q : ℝ} (hB : 2 < B) (hBA : B ≤ A) (ha : 1 < a B A)
    (hc : c B A ≤ 0) (he : 0 ≤ Wu04MainClassical.e B A) (hr : 1 ≤ ratio B A)
    (hy : 1 ≤ yu B A/yl B A) (hp : p ≤ log (A/B))
    (hq : q ≤ log ((A-1)/(B-1))) (hq0 : 0 ≤ q) : paidJ B A p q ≤ lowerJ B A := by
  rw [collect_j hB hBA ha]
  have hr' := mul_le_mul_of_nonpos_left (log_le_V hr) hc
  have he' := mul_le_mul_of_nonneg_left (add_le_add (log_lower hy) hp) he
  have hla := log_lower (by linarith : 1≤a B A)
  have hla0 := log_nonneg (by linarith : 1≤a B A)
  have hq' := mul_le_mul hla hq hq0 hla0
  unfold paidJ collectedJ
  linarith only [hr',he',hq']

def lRest (A : ℝ) : ℝ := (3/5)*((A-3)/6+8/(3*(A-1))-4/3)+
  (2/5)*(8/(A-1)-4/(A-1)^2+16/(9*(A-1)^3)-29/9)

theorem collect_l {A : ℝ} (hA : 3 ≤ A) : upperL A =
    lRest A-(1/10)*log (A-2)+(28/15)*log ((A-1)/2) := by
  rw [log_div (by linarith : A-1≠0) (by norm_num : (2:ℝ)≠0)]
  unfold upperL vPrim upperPrimitive lowerLPrim lRest
  norm_num only [show (2:ℝ)-1=1 by norm_num,log_one]
  rw [show A-1-1=A-2 by ring]
  ring

end

end Wu04MainCollection

end

section

-- Source: Wu04MainPayment

namespace Wu04MainPayment

open Wu2008DoubleSieve Real SecondFunctionalParameters SharpLogRecurrence JointLogTotalComparison

open Wu04MainClassical Wu04MainCollection Wu04MainProducer

open Wu04FullPsiCostCertificate Wu04MainTail

noncomputable section

def pS : List ℝ := [454/353,353/290,145/122,61/55]

def pK : List ℝ := [353/290,145/122]

def qS : List ℝ := [6/5,17/16,190/153,20/19,253/200,254/253,177/127]

def qK : List ℝ := [17/16,190/153,20/19,253/200]

def lS : List ℝ := [6/5,6/5,17/16,190/153,20/19,253/200,254/253]

def lK : List ℝ := [6/5,6/5,17/16]

def uS : List ℝ := [253/200,254/253,177/127]

def uK : List ℝ := [253/200]

def jSPaid : ℝ := paidJ row1.s row1.S (pay pS) (pay qS)

def jKPaid : ℝ := paidJ row1.kappa3 row1.kappa1 (pay pK) (pay qK)

def lSPaid : ℝ := lRest row1.S-(1/10)*pay lS+(28/15)*upperPay uS

def lKPaid : ℝ := lRest row1.kappa1-(1/10)*pay lK+(28/15)*upperPay uK

def classicalPaid : ℝ := jSPaid+jKPaid-2*lSPaid-2*lKPaid+
  2*lowerLog (20/19)-V (10/9)

theorem jS_payment : jSPaid ≤ lowerJ row1.s row1.S := by
  have hp := lower_product pS (by norm_num [pS])
  have hq := lower_product qS (by norm_num [qS])
  have hp' : pS.prod = row1.S/row1.s := by norm_num [pS,row1]
  have hq' : qS.prod = (row1.S-1)/(row1.s-1) := by norm_num [qS,row1]
  rw [hp'] at hp
  rw [hq'] at hq
  apply paid_j (by norm_num [row1]) (by norm_num [row1])
    (by norm_num [a,row1]) (by norm_num [c,b,a,row1])
    (by norm_num [Wu04MainClassical.e,d,b,a,row1])
    (by norm_num [ratio,yl,yu,b,a,row1]) (by norm_num [yu,yl,b,a,row1]) hp.2 hq.2 hq.1

theorem jK_payment : jKPaid ≤ lowerJ row1.kappa3 row1.kappa1 := by
  have hp := lower_product pK (by norm_num [pK])
  have hq := lower_product qK (by norm_num [qK])
  have hp' : pK.prod = row1.kappa1/row1.kappa3 := by norm_num [pK,row1]
  have hq' : qK.prod = (row1.kappa1-1)/(row1.kappa3-1) := by norm_num [qK,row1]
  rw [hp'] at hp
  rw [hq'] at hq
  apply paid_j (by norm_num [row1]) (by norm_num [row1])
    (by norm_num [a,row1]) (by norm_num [c,b,a,row1])
    (by norm_num [Wu04MainClassical.e,d,b,a,row1])
    (by norm_num [ratio,yl,yu,b,a,row1]) (by norm_num [yu,yl,b,a,row1]) hp.2 hq.2 hq.1

theorem lS_payment : upperL row1.S ≤ lSPaid := by
  have hl := (lower_product lS (by norm_num [lS])).2
  have hu := upper_product uS (by norm_num [uS])
  have hl' : lS.prod = row1.S-2 := by norm_num [lS,row1]
  have hu' : uS.prod = (row1.S-1)/2 := by norm_num [uS,row1]
  rw [hl'] at hl
  rw [hu'] at hu
  rw [collect_l (by norm_num [row1])]
  unfold lSPaid
  linarith only [hl,hu]

theorem lK_payment : upperL row1.kappa1 ≤ lKPaid := by
  have hl := (lower_product lK (by norm_num [lK])).2
  have hu := upper_product uK (by norm_num [uK])
  have hl' : lK.prod = row1.kappa1-2 := by norm_num [lK,row1]
  have hu' : uK.prod = (row1.kappa1-1)/2 := by norm_num [uK,row1]
  rw [hl'] at hl
  rw [hu'] at hu
  rw [collect_l (by norm_num [row1])]
  unfold lKPaid
  linarith only [hl,hu]

theorem classical_payment : classicalPaid ≤ Wu08OriginalPsiRecovery.classicalNumerator row1 := by
  have hj := (jS_payment.trans (lower_j (by norm_num [row1]) (by norm_num [row1]) (by norm_num [a,row1])))
  have hk := (jK_payment.trans (lower_j (by norm_num [row1]) (by norm_num [row1]) (by norm_num [a,row1])))
  have hl := (upper_l (by norm_num [row1] : 3≤row1.S)).trans lS_payment
  have hm := (upper_l (by norm_num [row1] : 3≤row1.kappa1)).trans lK_payment
  have hn := (Wu04FullPsiClassical.l_small_upper (by norm_num [row1] : 2<row1.kappa2)
    (by norm_num [row1])).trans Wu04FullPsiLower.first_small_L_bound
  unfold classicalPaid Wu08OriginalPsiRecovery.classicalNumerator
  linarith only [hj,hk,hl,hm,hn]

theorem classical_rational : (239103:ℝ)/1000000 ≤ classicalPaid := by
  norm_num [classicalPaid,jSPaid,jKPaid,lSPaid,lKPaid,paidJ,lRest,ratio,rest,yl,yu,
    c,Wu04MainClassical.e,h2,h3,d,b,a,pay,upperPay,pS,pK,qS,qK,lS,lK,uS,uK,row1,lowerLog,upperLog,V]

end

end Wu04MainPayment

end

section

-- Source: Wu04MainConsumer

namespace Wu04MainConsumer

open Wu2008DoubleSieve ActualNineFeedback NodeExtension SecondFunctionalParameters

open Wu08OriginalPsiRecovery Wu04MainPayment Wu04MainProducer

noncomputable section

theorem first_classical : (239103:ℝ)/1000000 ≤ classicalNumerator row1 :=
  classical_rational.trans classical_payment

end

end Wu04MainConsumer

end

section

-- Source: Wu04FactorEnvelopes

namespace Wu04FactorEnvelopes

open Wu2008DoubleSieve Real Set MeasureTheory SharpLogRecurrence JointLogTotalComparison

noncomputable section

def leftFactor (x : ℝ) : ℝ := (1+x)/2

def rightFactor (x : ℝ) : ℝ := 2*x/(1+x)

def lower (x : ℝ) : ℝ := lowerLog (leftFactor x)+lowerLog (rightFactor x)

def upper (x : ℝ) : ℝ := V (leftFactor x)+V (rightFactor x)

theorem factors {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ leftFactor x ∧ 1 ≤ rightFactor x ∧ leftFactor x*rightFactor x=x := by
  have hp : 0<1+x := by linarith
  refine ⟨by unfold leftFactor; linarith, ?_, ?_⟩
  · unfold rightFactor
    exact (one_le_div hp).2 (by linarith)
  · unfold leftFactor rightFactor
    field_simp

theorem exact_log {x : ℝ} (hx : 1 ≤ x) :
    log x=log (leftFactor x)+log (rightFactor x) := by
  obtain ⟨ha,hb,he⟩ := factors hx
  calc
    log x = log (leftFactor x*rightFactor x) := congrArg log he.symm
    _ = _ := log_mul (by linarith : leftFactor x≠0) (by linarith : rightFactor x≠0)

theorem lower_le_log {x : ℝ} (hx : 1 ≤ x) : lower x ≤ log x := by
  rw [exact_log hx]
  exact add_le_add (log_lower (factors hx).1) (log_lower (factors hx).2.1)

theorem log_le_upper {x : ℝ} (hx : 1 ≤ x) : log x ≤ upper x := by
  rw [exact_log hx]
  exact add_le_add (log_le_V (factors hx).1) (log_le_V (factors hx).2.1)

private theorem wu1357_leftFactor_continuous : Continuous leftFactor :=
  (continuous_const.add continuous_id).div_const _

private theorem wu1357_rightFactor_continuousAt {x : ℝ} (hx : 0 < x) : ContinuousAt rightFactor x := by
  have hn : Continuous (fun t : ℝ => 2*t) := continuous_id.const_mul 2
  have hd : Continuous (fun t : ℝ => 1+t) := continuous_const.add continuous_id
  exact hn.continuousAt.div hd.continuousAt (by linarith : (1+x : ℝ) ≠ 0)

private theorem wu1357_lowerLog_continuousAt {x : ℝ} (hx : 0 < x) : ContinuousAt lowerLog x := by
  have hn : Continuous (fun t : ℝ => t-1) := continuous_id.sub continuous_const
  have hd : Continuous (fun t : ℝ => t+1) := continuous_id.add continuous_const
  have hq := hn.continuousAt.div hd.continuousAt (by linarith : (x+1 : ℝ) ≠ 0)
  exact (hq.const_mul 2).add (((hq.pow 3).const_mul 2).div_const 3)

private theorem wu1357_v_continuousAt {x : ℝ} (hx : 0 < x) : ContinuousAt V x := by
  have hn : Continuous (fun t : ℝ => (t-1)*(t^2+10*t+1)) := by fun_prop
  have hd : Continuous (fun t : ℝ => 6*t*(t+1)) := by fun_prop
  have hu : ContinuousAt upperLog x := hn.continuousAt.div hd.continuousAt
    (by positivity : (6*x*(x+1) : ℝ) ≠ 0)
  exact ((hu.const_mul 3).add ((wu1357_lowerLog_continuousAt hx).const_mul 2)).div_const 5

theorem lower_continuous {x : ℝ} (hx : 0<x) : ContinuousAt lower x := by
  have hl : 0<leftFactor x := by unfold leftFactor; positivity
  have hr : 0<rightFactor x := by unfold rightFactor; positivity
  exact ((wu1357_lowerLog_continuousAt hl).comp wu1357_leftFactor_continuous.continuousAt).add
    ((wu1357_lowerLog_continuousAt hr).comp (wu1357_rightFactor_continuousAt hx))

theorem upper_continuous {x : ℝ} (hx : 0<x) : ContinuousAt upper x := by
  have hl : 0<leftFactor x := by unfold leftFactor; positivity
  have hr : 0<rightFactor x := by unfold rightFactor; positivity
  exact ((wu1357_v_continuousAt hl).comp wu1357_leftFactor_continuous.continuousAt).add
    ((wu1357_v_continuousAt hr).comp (wu1357_rightFactor_continuousAt hx))

def jDensity (B A t : ℝ) : ℝ :=
  (log (Wu04MainClassical.a B A)+lower ((A*t-1)/Wu04MainClassical.a B A))/(t*(1-t))

def jIntegral (B A : ℝ) : ℝ := ∫ t in (1-1/B)..(1-1/A), jDensity B A t

theorem j_domain {A B : ℝ} (hB : 2<B) (hBA : B≤A)
    (ha : 1<Wu04MainClassical.a B A) {t : ℝ}
    (ht : t ∈ Icc (1-1/B) (1-1/A)) :
    0<t ∧ t<1 ∧ 1≤(A*t-1)/Wu04MainClassical.a B A := by
  have hB0 : 0<B := by linarith
  have hA0 : 0<A := hB0.trans_le hBA
  have hl : 0<1-1/B := by
    apply sub_pos.mpr
    simpa only [one_div_one] using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) (by linarith : (1:ℝ)<B)
  have hu : 1-1/A<1 := sub_lt_self 1 (one_div_pos.mpr hA0)
  refine ⟨hl.trans_le ht.1,ht.2.trans_lt hu,?_⟩
  apply (one_le_div (by linarith : 0<Wu04MainClassical.a B A)).2
  unfold Wu04MainClassical.a
  nlinarith [ht.1]

theorem j_integrable {A B : ℝ} (hB : 2<B) (hBA : B≤A)
    (ha : 1<Wu04MainClassical.a B A) :
    IntervalIntegrable (jDensity B A) volume (1-1/B) (1-1/A) := by
  have hab : 1-1/B≤1-1/A := sub_le_sub_left
    (one_div_le_one_div_of_le (by linarith) hBA) 1
  apply ContinuousOn.intervalIntegrable_of_Icc (μ:=volume) (h:=hab)
  intro t ht
  obtain ⟨ht0,ht1,hx⟩ := j_domain hB hBA ha ht
  apply ContinuousAt.continuousWithinAt
  have harg : Continuous (fun v : ℝ => (A*v-1)/Wu04MainClassical.a B A) :=
    ((continuous_id.const_mul A).sub continuous_const).div_const _
  have hd : Continuous (fun v : ℝ => v*(1-v)) :=
    continuous_id.mul (continuous_const.sub continuous_id)
  have hn : ContinuousAt (fun v : ℝ => lower ((A*v-1)/Wu04MainClassical.a B A)) t :=
    (lower_continuous (by linarith : 0 < (A*t-1)/Wu04MainClassical.a B A)).comp'
      (f := fun v => (A*v-1)/Wu04MainClassical.a B A) harg.continuousAt
  exact (continuousAt_const.add hn).div hd.continuousAt
    (mul_ne_zero ht0.ne' (by linarith : (1-t : ℝ) ≠ 0))

theorem j_lower {A B : ℝ} (hB : 2<B) (hBA : B≤A)
    (ha : 1<Wu04MainClassical.a B A) : jIntegral B A ≤ fourthRowClassicalJ B A := by
  have hab : 1-1/B≤1-1/A := sub_le_sub_left
    (one_div_le_one_div_of_le (by linarith) hBA) 1
  apply intervalIntegral.integral_mono_on hab (j_integrable hB hBA ha)
    (fourthRowClassical_J_integrable hBA hB)
  intro t ht
  obtain ⟨ht0,ht1,hx⟩ := j_domain hB hBA ha ht
  have ha0 : 0<Wu04MainClassical.a B A := by linarith
  have hz : 0<A*t-1 := by
    have hh := (one_le_div ha0).1 hx
    linarith
  have hlog := lower_le_log hx
  rw [log_div hz.ne' ha0.ne'] at hlog
  unfold jDensity
  apply div_le_div_of_nonneg_right (by linarith only [hlog])
  exact mul_nonneg ht0.le (by linarith)

def lDensity (t : ℝ) : ℝ := upper (t-1)/t

def lIntegral (A : ℝ) : ℝ := ∫ t in (2:ℝ)..(A-1), lDensity t

theorem l_integrable {A : ℝ} (hA : 3≤A) : IntervalIntegrable lDensity volume 2 (A-1) := by
  apply ContinuousOn.intervalIntegrable_of_Icc (μ:=volume) (h:=by linarith)
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have harg : Continuous (fun v : ℝ => v-1) := continuous_id.sub continuous_const
  have hn : ContinuousAt (fun v : ℝ => upper (v-1)) t :=
    (upper_continuous (by linarith [ht.1] : 0 < t-1)).comp'
      (f := fun v : ℝ => v-1) harg.continuousAt
  exact hn.div continuous_id.continuousAt (by linarith [ht.1] : t ≠ 0)

theorem l_upper {A : ℝ} (hA : 3≤A) : fourthRowClassicalL A≤lIntegral A := by
  apply intervalIntegral.integral_mono_on (by linarith)
    (fourthRowClassical_L_integrable (by linarith)) (l_integrable hA)
  intro t ht
  exact div_le_div_of_nonneg_right (log_le_upper (by linarith [ht.1])) (by linarith [ht.1])

end

end Wu04FactorEnvelopes

end

section

-- Source: Wu04FactorLPrimitive

namespace Wu04FactorLPrimitive

open Wu2008DoubleSieve Wu04FactorEnvelopes Real Set MeasureTheory

open SharpLogRecurrence JointLogTotalComparison

noncomputable section

def rationalPart (t : ℝ) : ℝ :=
  t/20+2/(5*t)+32/(15*(t+2))-64/(15*(t+2)^2)-32/(81*(3*t-2))+64/(405*(3*t-2)^2)

def primitive (t : ℝ) : ℝ := rationalPart t+log t/5-log (t-1)/20+
  (56/15)*log (t+2)-(536/405)*log (3*t-2)

theorem rational_deriv {t : ℝ} (ht : 2≤t) :
    HasDerivAt rationalPart
      (1/20-2/(5*t^2)-32/(15*(t+2)^2)+128/(15*(t+2)^3)+
        32/(27*(3*t-2)^2)-128/(135*(3*t-2)^3)) t := by
  have ht0 : t≠0 := by linarith
  have hp : t+2≠0 := by linarith
  have hq : 3*t-2≠0 := by linarith
  have dp := (hasDerivAt_id t).add_const 2
  have dq := ((hasDerivAt_id t).const_mul 3).sub_const 2
  have hh := ((((((hasDerivAt_id t).div_const 20).add
    ((hasDerivAt_const t (2:ℝ)).div ((hasDerivAt_id t).const_mul 5)
      (by simpa using mul_ne_zero (by norm_num : (5:ℝ)≠0) ht0))).add
    ((hasDerivAt_const t (32:ℝ)).div (dp.const_mul 15)
      (by simpa using mul_ne_zero (by norm_num : (15:ℝ)≠0) hp))).sub
    ((hasDerivAt_const t (64:ℝ)).div ((dp.pow 2).const_mul 15)
      (by simpa using mul_ne_zero (by norm_num : (15:ℝ)≠0) (pow_ne_zero 2 hp)))).sub
    ((hasDerivAt_const t (32:ℝ)).div (dq.const_mul 81)
      (by simpa using mul_ne_zero (by norm_num : (81:ℝ)≠0) hq))).add
    ((hasDerivAt_const t (64:ℝ)).div ((dq.pow 2).const_mul 405)
      (by simpa using mul_ne_zero (by norm_num : (405:ℝ)≠0) (pow_ne_zero 2 hq)))
  convert hh using 1 <;> first | rfl | (dsimp; field_simp [ht0,hp,hq]; ring)

theorem primitive_deriv {t : ℝ} (ht : 2≤t) : HasDerivAt primitive (lDensity t) t := by
  have ht0 : t≠0 := by linarith
  have hm : t-1≠0 := by linarith
  have hp : t+2≠0 := by linarith
  have hq : 3*t-2≠0 := by linarith
  have hh := ((((rational_deriv ht).add ((hasDerivAt_log ht0).div_const 5)).sub
    ((((hasDerivAt_id t).sub_const 1).log hm).div_const 20)).add
    ((((hasDerivAt_id t).add_const 2).log hp).const_mul (56/15))).sub
    (((((hasDerivAt_id t).const_mul 3).sub_const 2).log hq).const_mul (536/405))
  convert hh using 1 <;> try rfl
  · have hq' : 2*(t-1)+t≠0 := by linarith
    dsimp [lDensity,upper,V,lowerLog,upperLog,leftFactor,rightFactor]
    field_simp [ht0,hm,hp,hq,hq']
    ring_nf
    have hn : -8+t*36-t^2*54+t^3*27≠0 := by
      convert pow_ne_zero 3 hq using 1
      ring
    field_simp [hn]
    ring

def upperL (A : ℝ) : ℝ := primitive (A-1)-primitive 2

theorem integral_eq {A : ℝ} (hA : 3≤A) : lIntegral A=upperL A := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=primitive)
  · intro t ht
    rw [uIcc_of_le (by linarith : (2:ℝ)≤A-1)] at ht
    exact primitive_deriv ht.1
  · exact l_integrable hA

theorem actual_upper {A : ℝ} (hA : 3≤A) : fourthRowClassicalL A≤upperL A := by
  rw [← integral_eq hA]
  exact l_upper hA

theorem collected {A : ℝ} (hA : 3≤A) : upperL A=
    rationalPart (A-1)-rationalPart 2 + log ((A-1)/2)/5-log (A-2)/20+
    (976/405)*log ((A+1)/4)-(536/405)*log ((3*A-5)/(A+1)) := by
  have h1 : A-1≠0 := by linarith
  have h2 : A-2≠0 := by linarith
  have h3 : A+1≠0 := by linarith
  have h4 : 3*A-5≠0 := by linarith
  rw [log_div h1 (by norm_num : (2:ℝ)≠0),
    log_div h3 (by norm_num : (4:ℝ)≠0),log_div h4 h3]
  unfold upperL primitive
  norm_num only [show (2:ℝ)-1=1 by norm_num,show (2:ℝ)+2=4 by norm_num,
    show 3*(2:ℝ)-2=4 by norm_num,log_one]
  rw [show A-1-1=A-2 by ring,show A-1+2=A+1 by ring,show 3*(A-1)-2=3*A-5 by ring]
  ring

end

end Wu04FactorLPrimitive

end

section

-- Source: Wu04FactorJPrimitive

namespace Wu04FactorJPrimitive

open Wu2008DoubleSieve Wu04FactorEnvelopes Real Set MeasureTheory SharpLogRecurrence

noncomputable section

def cubic (z : ℝ) : ℝ := 2*z+2*z^3/3

def c0 (k h v : ℝ) : ℝ := cubic (k+h/v)

def c1 (k h u v : ℝ) : ℝ := cubic (k+h/(u+v))

def h2 (k h u v : ℝ) : ℝ :=
  2*k*h^2*(1/(u+v)-1/v)+(2*h^3/3)*(1/(u+v)^2-1/v^2)

def h3 (h u v : ℝ) : ℝ := (2*h^3/3)*(1/(u+v)-1/v)

def mobiusPrim (k h u v t : ℝ) : ℝ :=
  c0 k h v*log t-c1 k h u v*log (1-t)+
  (c1 k h u v-c0 k h v)*log (u*t+v)-h2 k h u v/(u*t+v)-h3 h u v/(2*(u*t+v)^2)

theorem mobius_deriv {k h u v t : ℝ} (hv : v≠0) (hw : u+v≠0)
    (ht : t≠0) (ht1 : 1-t≠0) (hy : u*t+v≠0) :
    HasDerivAt (mobiusPrim k h u v) (cubic (k+h/(u*t+v))/(t*(1-t))) t := by
  have dy := ((hasDerivAt_id t).const_mul u).add_const v
  have hh := (((((hasDerivAt_log ht).const_mul (c0 k h v)).sub
    ((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).log ht1).const_mul (c1 k h u v))).add
    ((dy.log hy).const_mul (c1 k h u v-c0 k h v))).sub
    ((hasDerivAt_const t (h2 k h u v)).div dy hy)).sub
    ((hasDerivAt_const t (h3 h u v)).div ((dy.pow 2).const_mul 2)
      (by simpa using mul_ne_zero (by norm_num : (2:ℝ)≠0) (pow_ne_zero 2 hy)))
  convert hh using 1 <;> try rfl
  · dsimp [c0,c1,cubic,h2,h3]
    field_simp [hv,hw,ht,ht1,hy]
    ring

theorem cayley_div {p q : ℝ} (hq : q≠0) (hpq : p+q≠0) :
    (p/q-1)/(p/q+1)=(p-q)/(p+q) := by
  field_simp [hq,hpq]

def primitive (B A t : ℝ) : ℝ :=
  let a := Wu04MainClassical.a B A
  log a*(log t-log (1-t))+
    mobiusPrim 1 (-4*a) A (3*a-1) t+
    mobiusPrim (1/3) (-4*a/3) (3*A) (a-3) t

theorem primitive_deriv {A B t : ℝ} (hB : 2<B) (hBA : B≤A)
    (ha : 1<Wu04MainClassical.a B A) (ha3 : Wu04MainClassical.a B A≠3)
    (ht : t ∈ Icc (1-1/B) (1-1/A)) : HasDerivAt (primitive B A) (jDensity B A t) t := by
  let a := Wu04MainClassical.a B A
  have ha1 : 1<a := ha
  obtain ⟨ht0,ht1,hx⟩ := j_domain hB hBA ha ht
  have hA0 : 0<A := by linarith
  have ha0 : 0<a := by linarith
  have hAt : a+1≤A*t := by
    have hh := (one_le_div ha0).1 hx
    linarith
  have hne : a-3≠0 := sub_ne_zero.mpr ha3
  have hy : A*t+(3*a-1)≠0 := by nlinarith
  have hy' : 3*A*t+(a-3)≠0 := by nlinarith
  have hm := mobius_deriv (k:=1) (h:= -4*a) (u:=A) (v:=3*a-1)
    (by linarith) (by linarith) ht0.ne' (by linarith) hy
  have hn := mobius_deriv (k:=(1:ℝ)/3) (h:= -4*a/3) (u:=3*A) (v:=a-3)
    hne (by nlinarith) ht0.ne' (by linarith) hy'
  have hh := ((((hasDerivAt_log ht0.ne').sub
    (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).log (by linarith : 1-t≠0))).const_mul (log a)).add hm).add hn
  have hz1 : (leftFactor ((A*t-1)/a)-1)/(leftFactor ((A*t-1)/a)+1)=
      1+(-4*a)/(A*t+(3*a-1)) := by
    have he : leftFactor ((A*t-1)/a)=(A*t+a-1)/(2*a) := by
      unfold leftFactor
      field_simp [ha0.ne']
      ring
    rw [he,cayley_div (by positivity : 2*a≠0) (by nlinarith : A*t+a-1+2*a≠0)]
    rw [show A*t+a-1+2*a=A*t+(3*a-1) by ring]
    rw [show A*t+a-1-2*a=(A*t+(3*a-1))+(-4*a) by ring,add_div,div_self hy]
  have hz2 : (rightFactor ((A*t-1)/a)-1)/(rightFactor ((A*t-1)/a)+1)=
      1/3+(-4*a/3)/(3*A*t+(a-3)) := by
    have hx2 : A*t-1+a≠0 := by nlinarith
    have he : rightFactor ((A*t-1)/a)=2*(A*t-1)/(A*t-1+a) := by
      unfold rightFactor
      field_simp [ha0.ne',hx2,show a+(A*t-1)≠0 by linarith]
      ring
    rw [he,cayley_div hx2 (by nlinarith : 2*(A*t-1)+(A*t-1+a)≠0)]
    rw [show 2*(A*t-1)+(A*t-1+a)=3*A*t+(a-3) by ring]
    rw [show 2*(A*t-1)-(A*t-1+a)=(1/3)*(3*A*t+(a-3))+(-4*a/3) by ring, add_div,mul_div_cancel_right₀ _ hy']
  convert hh using 1 <;> try rfl
  · change (log a+lower ((A*t-1)/a))/(t*(1-t))=_
    unfold lower lowerLog
    rw [hz1,hz2]
    dsimp [cubic]
    field_simp [ht0.ne',show 1-t≠0 by linarith]
    ring

def lowerJ (B A : ℝ) : ℝ := primitive B A (1-1/A)-primitive B A (1-1/B)

theorem integral_eq {A B : ℝ} (hB : 2<B) (hBA : B≤A)
    (ha : 1<Wu04MainClassical.a B A) (ha3 : Wu04MainClassical.a B A≠3) :
    jIntegral B A=lowerJ B A := by
  have hab : 1-1/B≤1-1/A := sub_le_sub_left (one_div_le_one_div_of_le (by linarith) hBA) 1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=primitive B A)
  · intro t ht
    rw [uIcc_of_le hab] at ht
    exact primitive_deriv hB hBA ha ha3 ht
  · exact j_integrable hB hBA ha

theorem actual_lower {A B : ℝ} (hB : 2<B) (hBA : B≤A)
    (ha : 1<Wu04MainClassical.a B A) (ha3 : Wu04MainClassical.a B A≠3) :
    lowerJ B A≤fourthRowClassicalJ B A := by
  rw [← integral_eq hB hBA ha ha3]
  exact j_lower hB hBA ha

end

end Wu04FactorJPrimitive

end

section

-- Source: Wu04FactorConsumer

namespace Wu04FactorConsumer

open Wu2008DoubleSieve Real SecondFunctionalParameters ActualNineFeedback NodeExtension

open Wu08OriginalPsiRecovery SharpLogRecurrence JointLogTotalComparison

noncomputable section

def classicalCertificate : ℝ :=
  Wu04FactorJPrimitive.lowerJ row1.s row1.S+
  Wu04FactorJPrimitive.lowerJ row1.kappa3 row1.kappa1-
  2*Wu04FactorLPrimitive.upperL row1.S-2*Wu04FactorLPrimitive.upperL row1.kappa1+
  2*lowerLog (20/19)-V (10/9)

theorem classical_lower : classicalCertificate≤classicalNumerator row1 := by
  have hj := Wu04FactorJPrimitive.actual_lower
    (by norm_num [row1] : 2<row1.s) (by norm_num [row1] : row1.s≤row1.S)
    (by norm_num [Wu04MainClassical.a,row1]) (by norm_num [Wu04MainClassical.a,row1])
  have hk := Wu04FactorJPrimitive.actual_lower
    (by norm_num [row1] : 2<row1.kappa3) (by norm_num [row1] : row1.kappa3≤row1.kappa1)
    (by norm_num [Wu04MainClassical.a,row1]) (by norm_num [Wu04MainClassical.a,row1])
  have hl := Wu04FactorLPrimitive.actual_upper (by norm_num [row1] : 3≤row1.S)
  have hm := Wu04FactorLPrimitive.actual_upper (by norm_num [row1] : 3≤row1.kappa1)
  have hn := (Wu04FullPsiClassical.l_small_upper (by norm_num [row1] : 2<row1.kappa2)
    (by norm_num [row1])).trans Wu04FullPsiLower.first_small_L_bound
  unfold classicalCertificate classicalNumerator
  linarith only [hj,hk,hl,hm,hn]

end

end Wu04FactorConsumer

end

section

-- Source: Wu04WholeCollection

namespace Wu04WholeCollection

open Wu2008DoubleSieve Real SharpLogRecurrence JointLogTotalComparison

open Wu04FactorEnvelopes Wu04FactorJPrimitive

noncomputable section

def low (x : ℝ) : ℝ := if 1≤x then lower x else -upper (1/x)

def up (x : ℝ) : ℝ := if 1≤x then upper x else -lower (1/x)

theorem bounds {x : ℝ} (hx : 0<x) : low x≤log x ∧ log x≤up x := by
  by_cases h : 1≤x
  · simpa [low,up,h] using And.intro (lower_le_log h) (log_le_upper h)
  · have hi : 1≤1/x := (le_div_iff₀ hx).2 (by linarith)
    have hl := lower_le_log hi
    have hu := log_le_upper hi
    simp only [one_div,log_inv] at hl hu
    simp only [low,up,ite_eq_right h,one_div]
    constructor <;> linarith only [hl,hu]

def pay (xs : List ℝ) : ℝ := (xs.map lower).sum

def upperPay (xs : List ℝ) : ℝ := (xs.map upper).sum

theorem product_bounds (xs : List ℝ) (hx : ∀ x∈xs, (1:ℝ)≤x) :
    0≤pay xs ∧ pay xs≤log xs.prod ∧ log xs.prod≤upperPay xs := by
  induction xs with
  | nil => simp [pay,upperPay]
  | cons x xs ih =>
    have hxx := hx x (by simp)
    have hxs : ∀ t∈xs, (1:ℝ)≤t := fun t ht => hx t (by simp [ht])
    obtain ⟨hp,hl,hu⟩ := ih hxs
    have hprod : 0<xs.prod := List.prod_pos (fun t ht => lt_of_lt_of_le (by norm_num) (hxs t ht))
    have hx0 : 0<x := by linarith
    have hll : 0≤lower x := by
      unfold lower lowerLog
      have h1 := (factors hxx).1
      have h2 := (factors hxx).2.1
      positivity
    have hlow := lower_le_log hxx
    have hup := log_le_upper hxx
    simp only [pay,upperPay,List.map_cons,List.sum_cons,List.prod_cons]
    rw [log_mul hx0.ne' hprod.ne']
    change 0≤lower x+pay xs ∧ lower x+pay xs≤log x+log xs.prod ∧
      log x+log xs.prod≤upper x+upperPay xs
    exact ⟨add_nonneg hll hp,add_le_add hlow hl,add_le_add hup hu⟩

def signedLow (c x : ℝ) : ℝ := if 0≤c then c*low x else c*up x

theorem signed_bound (c : ℝ) {x : ℝ} (hx : 0<x) : signedLow c x≤c*log x := by
  by_cases hc : 0≤c
  · simpa [signedLow,hc] using mul_le_mul_of_nonneg_left (bounds hx).1 hc
  · simpa [signedLow,hc] using mul_le_mul_of_nonpos_left (bounds hx).2 (le_of_not_ge hc)

def yl (B u v : ℝ) : ℝ := u*(1-1/B)+v

def yu (A u v : ℝ) : ℝ := u*(1-1/A)+v

def ratio (B A u v : ℝ) : ℝ := (1-1/A)*yl B u v/((1-1/B)*yu A u v)

def rest (B A k h u v : ℝ) : ℝ :=
  -h2 k h u v*(1/yu A u v-1/yl B u v)-
    h3 h u v/2*(1/(yu A u v)^2-1/(yl B u v)^2)

def collected (B A k h u v : ℝ) : ℝ :=
  c0 k h v*log (ratio B A u v)+c1 k h u v*(log (yu A u v/yl B u v)+log (A/B))+
    rest B A k h u v

theorem logs {B A : ℝ} (hB : 1<B) (hA : 1<A) :
    log (A/B)=log (1-(1-1/B))-log (1-(1-1/A)) ∧
    log ((A-1)/(B-1))=log (1-1/A)-log (1-1/B)+log (A/B) := by
  have hB0 : 0<B := by linarith
  have hA0 : 0<A := by linarith
  have htB : 0<1-1/B := sub_pos.mpr (by
    simpa only [one_div_one] using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) hB)
  have htA : 0<1-1/A := sub_pos.mpr (by
    simpa only [one_div_one] using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) hA)
  constructor
  · rw [show 1-(1-1/B)=1/B by ring,show 1-(1-1/A)=1/A by ring,
      log_div hA0.ne' hB0.ne']
    simp only [one_div,log_inv]
    ring
  · have heA : A*(1-1/A)=A-1 := by field_simp
    have heB : B*(1-1/B)=B-1 := by field_simp
    have hAl := log_mul hA0.ne' htA.ne'
    have hBl := log_mul hB0.ne' htB.ne'
    rw [heA] at hAl
    rw [heB] at hBl
    rw [log_div (by linarith : A-1≠0) (by linarith : B-1≠0),
      log_div hA0.ne' hB0.ne',hAl,hBl]
    ring

theorem collect {B A k h u v : ℝ} (hB : 1<B) (hA : 1<A)
    (hl : 0<yl B u v) (hu : 0<yu A u v) :
    mobiusPrim k h u v (1-1/A)-mobiusPrim k h u v (1-1/B)=collected B A k h u v := by
  have htB : 0<1-1/B := sub_pos.mpr (by
    simpa only [one_div_one] using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) hB)
  have htA : 0<1-1/A := sub_pos.mpr (by
    simpa only [one_div_one] using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) hA)
  unfold collected ratio
  rw [log_div (mul_pos htA hl).ne' (mul_pos htB hu).ne',
    log_mul htA.ne' hl.ne',log_mul htB.ne' hu.ne',log_div hu.ne' hl.ne',(logs hB hA).1]
  unfold mobiusPrim rest yl yu
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def paid (B A k h u v p : ℝ) : ℝ :=
  signedLow (c0 k h v) (ratio B A u v)+
    signedLow (c1 k h u v) (yu A u v/yl B u v)+c1 k h u v*p+rest B A k h u v

theorem paid_bound {B A k h u v p : ℝ} (hr : 0<ratio B A u v)
    (hy : 0<yu A u v/yl B u v) (he : 0≤c1 k h u v) (hp : p≤log (A/B)) :
    paid B A k h u v p≤collected B A k h u v := by
  have h1 := signed_bound (c0 k h v) hr
  have h2 := signed_bound (c1 k h u v) hy
  have h3 := mul_le_mul_of_nonneg_left hp he
  unfold paid collected
  linarith only [h1,h2,h3]

end

end Wu04WholeCollection

end

section

-- Source: Wu04WholePayment

namespace Wu04WholePayment

open Wu2008DoubleSieve Real SharpLogRecurrence JointLogTotalComparison SecondFunctionalParameters

open Wu04FactorEnvelopes Wu04FactorJPrimitive Wu04WholeCollection

noncomputable section

def paidJ (B A p q : ℝ) : ℝ :=
  let a := Wu04MainClassical.a B A
  paid B A 1 (-4*a) A (3*a-1) p+
    paid B A (1/3) (-4*a/3) (3*A) (a-3) p+lower a*q

theorem collect_j {B A : ℝ} (hB : 1<B) (hA : 1<A)
    (hl1 : 0<yl B A (3*Wu04MainClassical.a B A-1))
    (hu1 : 0<yu A A (3*Wu04MainClassical.a B A-1))
    (hl2 : 0<yl B (3*A) (Wu04MainClassical.a B A-3))
    (hu2 : 0<yu A (3*A) (Wu04MainClassical.a B A-3)) :
    lowerJ B A=collected B A 1 (-4*Wu04MainClassical.a B A) A (3*Wu04MainClassical.a B A-1)+
      collected B A (1/3) (-4*Wu04MainClassical.a B A/3) (3*A) (Wu04MainClassical.a B A-3)+
      log (Wu04MainClassical.a B A)*log ((A-1)/(B-1)) := by
  rw [← collect hB hA hl1 hu1,← collect hB hA hl2 hu2,(logs hB hA).2,(logs hB hA).1]
  unfold lowerJ primitive
  ring

theorem pay_j {B A p q : ℝ} (hB : 1<B) (hA : 1<A) (ha : 1≤Wu04MainClassical.a B A)
    (hl1 : 0<yl B A (3*Wu04MainClassical.a B A-1))
    (hu1 : 0<yu A A (3*Wu04MainClassical.a B A-1))
    (hl2 : 0<yl B (3*A) (Wu04MainClassical.a B A-3))
    (hu2 : 0<yu A (3*A) (Wu04MainClassical.a B A-3))
    (hc1 : 0≤c1 1 (-4*Wu04MainClassical.a B A) A (3*Wu04MainClassical.a B A-1))
    (hc2 : 0≤c1 (1/3) (-4*Wu04MainClassical.a B A/3) (3*A) (Wu04MainClassical.a B A-3))
    (hp : p≤log (A/B)) (hq : q≤log ((A-1)/(B-1))) (hq0 : 0≤q) :
    paidJ B A p q≤lowerJ B A := by
  have htB : 0<1-1/B := sub_pos.mpr (by
    simpa only [one_div_one] using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) hB)
  have htA : 0<1-1/A := sub_pos.mpr (by
    simpa only [one_div_one] using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) hA)
  have hr1 : 0<ratio B A A (3*Wu04MainClassical.a B A-1) :=
    div_pos (mul_pos htA hl1) (mul_pos htB hu1)
  have hr2 : 0<ratio B A (3*A) (Wu04MainClassical.a B A-3) :=
    div_pos (mul_pos htA hl2) (mul_pos htB hu2)
  have h1 := paid_bound hr1 (div_pos hu1 hl1) hc1 hp
  have h2 := paid_bound hr2 (div_pos hu2 hl2) hc2 hp
  have h3 := mul_le_mul (lower_le_log ha) hq hq0 (log_nonneg ha)
  rw [collect_j hB hA hl1 hu1 hl2 hu2]
  exact add_le_add (add_le_add h1 h2) h3

def jSPaid : ℝ := paidJ row1.s row1.S (pay Wu04MainPayment.pS) (pay Wu04MainPayment.qS)

def jKPaid : ℝ := paidJ row1.kappa3 row1.kappa1 (pay Wu04MainPayment.pK) (pay Wu04MainPayment.qK)

theorem jS_payment : jSPaid≤lowerJ row1.s row1.S := by
  have hp := product_bounds Wu04MainPayment.pS (by norm_num [Wu04MainPayment.pS])
  have hq := product_bounds Wu04MainPayment.qS (by norm_num [Wu04MainPayment.qS])
  have hp' : Wu04MainPayment.pS.prod=row1.S/row1.s := by norm_num [Wu04MainPayment.pS,row1]
  have hq' : Wu04MainPayment.qS.prod=(row1.S-1)/(row1.s-1) := by norm_num [Wu04MainPayment.qS,row1]
  rw [hp'] at hp
  rw [hq'] at hq
  apply pay_j (by norm_num [row1]) (by norm_num [row1])
    (by norm_num [Wu04MainClassical.a,row1])
    (by norm_num [yl,Wu04MainClassical.a,row1]) (by norm_num [yu,Wu04MainClassical.a,row1])
    (by norm_num [yl,Wu04MainClassical.a,row1]) (by norm_num [yu,Wu04MainClassical.a,row1])
    (by norm_num [c1,cubic,Wu04MainClassical.a,row1]) (by norm_num [c1,cubic,Wu04MainClassical.a,row1]) hp.2.1 hq.2.1 hq.1

theorem jK_payment : jKPaid≤lowerJ row1.kappa3 row1.kappa1 := by
  have hp := product_bounds Wu04MainPayment.pK (by norm_num [Wu04MainPayment.pK])
  have hq := product_bounds Wu04MainPayment.qK (by norm_num [Wu04MainPayment.qK])
  have hp' : Wu04MainPayment.pK.prod=row1.kappa1/row1.kappa3 := by norm_num [Wu04MainPayment.pK,row1]
  have hq' : Wu04MainPayment.qK.prod=(row1.kappa1-1)/(row1.kappa3-1) := by norm_num [Wu04MainPayment.qK,row1]
  rw [hp'] at hp
  rw [hq'] at hq
  apply pay_j (by norm_num [row1]) (by norm_num [row1])
    (by norm_num [Wu04MainClassical.a,row1])
    (by norm_num [yl,Wu04MainClassical.a,row1]) (by norm_num [yu,Wu04MainClassical.a,row1])
    (by norm_num [yl,Wu04MainClassical.a,row1]) (by norm_num [yu,Wu04MainClassical.a,row1])
    (by norm_num [c1,cubic,Wu04MainClassical.a,row1]) (by norm_num [c1,cubic,Wu04MainClassical.a,row1]) hp.2.1 hq.2.1 hq.1

def paidL (A l u : ℝ) : ℝ :=
  Wu04FactorLPrimitive.rationalPart (A-1)-Wu04FactorLPrimitive.rationalPart 2+u/5-l/20+
    (976/405)*up ((A+1)/4)-(536/405)*low ((3*A-5)/(A+1))

theorem pay_l {A l u : ℝ} (hA : 3≤A) (hl : l≤log (A-2)) (hu : log ((A-1)/2)≤u) :
    Wu04FactorLPrimitive.upperL A≤paidL A l u := by
  rw [Wu04FactorLPrimitive.collected hA]
  have h1 := (bounds (show 0<(A+1)/4 by linarith)).2
  have h2 := (bounds (show 0<(3*A-5)/(A+1) from div_pos (by linarith) (by linarith))).1
  unfold paidL
  linarith only [h1,h2,hl,hu]

def lSPaid : ℝ := paidL row1.S (pay Wu04MainPayment.lS) (upperPay Wu04MainPayment.uS)

def lKPaid : ℝ := paidL row1.kappa1 (pay Wu04MainPayment.lK) (upperPay Wu04MainPayment.uK)

theorem lS_payment : Wu04FactorLPrimitive.upperL row1.S≤lSPaid := by
  have hl := product_bounds Wu04MainPayment.lS (by norm_num [Wu04MainPayment.lS])
  have hu := product_bounds Wu04MainPayment.uS (by norm_num [Wu04MainPayment.uS])
  have hl' : Wu04MainPayment.lS.prod=row1.S-2 := by norm_num [Wu04MainPayment.lS,row1]
  have hu' : Wu04MainPayment.uS.prod=(row1.S-1)/2 := by norm_num [Wu04MainPayment.uS,row1]
  rw [hl'] at hl
  rw [hu'] at hu
  exact pay_l (by norm_num [row1]) hl.2.1 hu.2.2

theorem lK_payment : Wu04FactorLPrimitive.upperL row1.kappa1≤lKPaid := by
  have hl := product_bounds Wu04MainPayment.lK (by norm_num [Wu04MainPayment.lK])
  have hu := product_bounds Wu04MainPayment.uK (by norm_num [Wu04MainPayment.uK])
  have hl' : Wu04MainPayment.lK.prod=row1.kappa1-2 := by norm_num [Wu04MainPayment.lK,row1]
  have hu' : Wu04MainPayment.uK.prod=(row1.kappa1-1)/2 := by norm_num [Wu04MainPayment.uK,row1]
  rw [hl'] at hl
  rw [hu'] at hu
  exact pay_l (by norm_num [row1]) hl.2.1 hu.2.2

def classicalPaid : ℝ := jSPaid+jKPaid-2*lSPaid-2*lKPaid+2*lowerLog (20/19)-V (10/9)

theorem certificate_payment : classicalPaid≤Wu04FactorConsumer.classicalCertificate := by
  have hj := jS_payment
  have hk := jK_payment
  have hl := lS_payment
  have hm := lK_payment
  unfold classicalPaid Wu04FactorConsumer.classicalCertificate
  linarith only [hj,hk,hl,hm]

theorem classical_rational : (239459:ℝ)/1000000≤classicalPaid := by
  norm_num [classicalPaid,jSPaid,jKPaid,lSPaid,lKPaid,paidJ,paidL,paid,signedLow,low,up,
    rest,ratio,yl,yu,c0,c1,cubic,h2,h3,Wu04MainClassical.a,pay,upperPay,
    Wu04MainPayment.pS,Wu04MainPayment.pK,Wu04MainPayment.qS,Wu04MainPayment.qK,
    Wu04MainPayment.lS,Wu04MainPayment.lK,Wu04MainPayment.uS,Wu04MainPayment.uK,
    Wu04FactorLPrimitive.rationalPart,lower,upper,leftFactor,rightFactor,lowerLog,upperLog,V,row1]

end

end Wu04WholePayment

end

section

-- Source: Wu04WholePaidActual

namespace Wu04WholePaidActual

open Wu2008DoubleSieve ActualNineFeedback NodeExtension SecondFunctionalParameters

open Wu08OriginalPsiRecovery Wu04WholePayment

noncomputable section

theorem first_classical : (239459:ℝ)/1000000≤classicalNumerator row1 :=
  classical_rational.trans (certificate_payment.trans Wu04FactorConsumer.classical_lower)

end

end Wu04WholePaidActual

end

section

-- Source: Wu04WholeReverseL

namespace Wu04WholeReverseL

open Wu2008DoubleSieve Real Set MeasureTheory SharpLogRecurrence JointLogTotalComparison

open Wu04FactorEnvelopes Wu04FactorLPrimitive

noncomputable section

theorem V_inverse {x : ℝ} (hx : 0<x) : V (1/x) = -V x := by
  have hp : x+1≠0 := by linarith
  have hp' : 1+x≠0 := by linarith
  unfold V lowerLog upperLog
  field_simp [hx.ne',hp,hp']
  ring

theorem factor_inverse {x : ℝ} (hx : 0<x) :
    leftFactor (1/x)=1/rightFactor x ∧ rightFactor (1/x)=1/leftFactor x := by
  have hp : 1+x≠0 := by linarith
  constructor <;> unfold leftFactor rightFactor <;> field_simp [hx.ne',hp]
  <;> ring

theorem upper_inverse {x : ℝ} (hx : 0<x) : upper (1/x) = -upper x := by
  obtain ⟨hl,hr⟩ := factor_inverse hx
  have hleft : 0<leftFactor x := by unfold leftFactor; positivity
  have hright : 0<rightFactor x := by unfold rightFactor; positivity
  unfold upper
  rw [hl,hr,V_inverse hright,V_inverse hleft]
  ring

theorem upper_le_log_small {x : ℝ} (hx : 0<x) (hx1 : x≤1) : upper x≤log x := by
  have h := log_le_upper ((le_div_iff₀ hx).2 (by linarith) : (1:ℝ)≤1/x)
  rw [upper_inverse hx] at h
  simp only [one_div,log_inv] at h
  linarith only [h]

theorem rational_deriv_small {t : ℝ} (ht : 1<t) :
    HasDerivAt rationalPart
      (1/20-2/(5*t^2)-32/(15*(t+2)^2)+128/(15*(t+2)^3)+
        32/(27*(3*t-2)^2)-128/(135*(3*t-2)^3)) t := by
  have ht0 : t≠0 := by linarith
  have hp : t+2≠0 := by linarith
  have hq : 3*t-2≠0 := by linarith
  have dp := (hasDerivAt_id t).add_const 2
  have dq := ((hasDerivAt_id t).const_mul 3).sub_const 2
  have hh := ((((((hasDerivAt_id t).div_const 20).add
    ((hasDerivAt_const t (2:ℝ)).div ((hasDerivAt_id t).const_mul 5)
      (by simpa using mul_ne_zero (by norm_num : (5:ℝ)≠0) ht0))).add
    ((hasDerivAt_const t (32:ℝ)).div (dp.const_mul 15)
      (by simpa using mul_ne_zero (by norm_num : (15:ℝ)≠0) hp))).sub
    ((hasDerivAt_const t (64:ℝ)).div ((dp.pow 2).const_mul 15)
      (by simpa using mul_ne_zero (by norm_num : (15:ℝ)≠0) (pow_ne_zero 2 hp)))).sub
    ((hasDerivAt_const t (32:ℝ)).div (dq.const_mul 81)
      (by simpa using mul_ne_zero (by norm_num : (81:ℝ)≠0) hq))).add
    ((hasDerivAt_const t (64:ℝ)).div ((dq.pow 2).const_mul 405)
      (by simpa using mul_ne_zero (by norm_num : (405:ℝ)≠0) (pow_ne_zero 2 hq)))
  convert hh using 1 <;> first | rfl | (dsimp; field_simp [ht0,hp,hq]; ring)

theorem primitive_deriv_small {t : ℝ} (ht : 1<t) : HasDerivAt primitive (lDensity t) t := by
  have ht0 : t≠0 := by linarith
  have hm : t-1≠0 := by linarith
  have hp : t+2≠0 := by linarith
  have hq : 3*t-2≠0 := by linarith
  have hh := ((((rational_deriv_small ht).add ((hasDerivAt_log ht0).div_const 5)).sub
    ((((hasDerivAt_id t).sub_const 1).log hm).div_const 20)).add
    ((((hasDerivAt_id t).add_const 2).log hp).const_mul (56/15))).sub
    (((((hasDerivAt_id t).const_mul 3).sub_const 2).log hq).const_mul (536/405))
  convert hh using 1 <;> try rfl
  · have hq' : 2*(t-1)+t≠0 := by linarith
    dsimp [lDensity,upper,V,lowerLog,upperLog,leftFactor,rightFactor]
    field_simp [ht0,hm,hp,hq,hq']
    ring_nf

theorem integrable_small {A : ℝ} (hA : 2<A) (hA3 : A≤3) :
    IntervalIntegrable lDensity volume (A-1) 2 := by
  apply ContinuousOn.intervalIntegrable_of_Icc (μ:=volume) (h:=by linarith)
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have harg : Continuous (fun v : ℝ => v-1) := continuous_id.sub continuous_const
  have hn : ContinuousAt (fun v : ℝ => upper (v-1)) t :=
    (upper_continuous (by linarith [ht.1] : 0 < t-1)).comp'
      (f := fun v : ℝ => v-1) harg.continuousAt
  exact hn.div continuous_id.continuousAt (by linarith [ht.1] : t ≠ 0)

theorem actual_upper_small {A : ℝ} (hA : 2<A) (hA3 : A≤3) :
    fourthRowClassicalL A≤upperL A := by
  have he : (∫ t in (A-1)..(2:ℝ), lDensity t)=primitive 2-primitive (A-1) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=primitive)
    · intro t ht
      rw [uIcc_of_le (by linarith : A-1≤2)] at ht
      exact primitive_deriv_small (by linarith [ht.1])
    · exact integrable_small hA hA3
  have h : (∫ t in (A-1)..(2:ℝ), lDensity t)≤
      ∫ t in (A-1)..(2:ℝ), log (t-1)/t := by
    apply intervalIntegral.integral_mono_on (by linarith) (integrable_small hA hA3)
      (fourthRowClassical_L_integrable hA).symm
    intro t ht
    exact div_le_div_of_nonneg_right (upper_le_log_small (by linarith [ht.1])
      (by linarith [ht.2])) (by linarith [ht.1])
  rw [he,intervalIntegral.integral_symm] at h
  change primitive 2-primitive (A-1)≤-fourthRowClassicalL A at h
  unfold upperL
  linarith only [h]

theorem collected_small {A : ℝ} (hA : 2<A) : upperL A=
    rationalPart (A-1)-rationalPart 2+log ((A-1)/2)/5-log (A-2)/20+
    (976/405)*log ((A+1)/4)-(536/405)*log ((3*A-5)/(A+1)) := by
  have h1 : A-1≠0 := by linarith
  have h2 : A-2≠0 := by linarith
  have h3 : A+1≠0 := by linarith
  have h4 : 3*A-5≠0 := by linarith
  rw [log_div h1 (by norm_num : (2:ℝ)≠0),
    log_div h3 (by norm_num : (4:ℝ)≠0),log_div h4 h3]
  unfold upperL primitive
  norm_num only [show (2:ℝ)-1=1 by norm_num,show (2:ℝ)+2=4 by norm_num,
    show 3*(2:ℝ)-2=4 by norm_num,log_one]
  rw [show A-1-1=A-2 by ring,show A-1+2=A+1 by ring,show 3*(A-1)-2=3*A-5 by ring]
  ring

end

end Wu04WholeReverseL

end

section

-- Source: Wu04WholeReversePaid

namespace Wu04WholeReversePaid

open Wu2008DoubleSieve Real SecondFunctionalParameters SharpLogRecurrence JointLogTotalComparison

open ActualNineFeedback NodeExtension Wu08OriginalPsiRecovery

open Wu04WholeCollection Wu04WholePayment Wu04FactorLPrimitive

noncomputable section

def smallPaid : ℝ := rationalPart (row1.kappa2-1)-rationalPart 2+
  up ((row1.kappa2-1)/2)/5-low (row1.kappa2-2)/20+
  (976/405)*up ((row1.kappa2+1)/4)-(536/405)*low ((3*row1.kappa2-5)/(row1.kappa2+1))

theorem small_payment : fourthRowClassicalL row1.kappa2≤ smallPaid := by
  apply (Wu04WholeReverseL.actual_upper_small (by norm_num [row1] : 2<row1.kappa2)
    (by norm_num [row1])).trans
  rw [Wu04WholeReverseL.collected_small (by norm_num [row1] : 2<row1.kappa2)]
  have h1 := (bounds (show 0<(row1.kappa2-1)/2 by norm_num [row1])).2
  have h2 := (bounds (show 0<row1.kappa2-2 by norm_num [row1])).1
  have h3 := (bounds (show 0<(row1.kappa2+1)/4 by norm_num [row1])).2
  have h4 := (bounds (show 0<(3*row1.kappa2-5)/(row1.kappa2+1) by norm_num [row1])).1
  unfold smallPaid
  linarith only [h1,h2,h3,h4]

def classicalPaid : ℝ := jSPaid+jKPaid-2*lSPaid-2*lKPaid-smallPaid

theorem classical_payment : classicalPaid≤ classicalNumerator row1 := by
  have hj := jS_payment.trans (Wu04FactorJPrimitive.actual_lower
    (by norm_num [row1] : 2<row1.s) (by norm_num [row1])
    (by norm_num [Wu04MainClassical.a,row1]) (by norm_num [Wu04MainClassical.a,row1]))
  have hk := jK_payment.trans (Wu04FactorJPrimitive.actual_lower
    (by norm_num [row1] : 2<row1.kappa3) (by norm_num [row1])
    (by norm_num [Wu04MainClassical.a,row1]) (by norm_num [Wu04MainClassical.a,row1]))
  have hl := (Wu04FactorLPrimitive.actual_upper (by norm_num [row1] : 3≤ row1.S)).trans lS_payment
  have hm := (Wu04FactorLPrimitive.actual_upper (by norm_num [row1] : 3≤ row1.kappa1)).trans lK_payment
  have hn := small_payment
  unfold classicalPaid classicalNumerator
  linarith only [hj,hk,hl,hm,hn]

theorem reverse_gain_paid : (96:ℝ)/1000000≤-2*lowerLog (20/19)+V (10/9)-smallPaid := by
  norm_num [smallPaid,Wu04FactorLPrimitive.rationalPart,low,up,Wu04FactorEnvelopes.lower,Wu04FactorEnvelopes.upper,
    Wu04FactorEnvelopes.leftFactor,Wu04FactorEnvelopes.rightFactor,lowerLog,upperLog,V,row1]

theorem classical_rational : (239555:ℝ)/1000000≤ classicalPaid := by
  have h := Wu04WholePayment.classical_rational
  have hg := reverse_gain_paid
  unfold classicalPaid Wu04WholePayment.classicalPaid at *
  linarith only [h,hg]

theorem first_classical : (239555:ℝ)/1000000≤ classicalNumerator row1 :=
  classical_rational.trans classical_payment

end

end Wu04WholeReversePaid

end

section

-- Source: Wu04WholeCostPaid

namespace Wu04WholeCostPaid

open Wu2008DoubleSieve SharpLogRecurrence JointLogTotalComparison

open SecondFunctionalParameters Wu04FullPsiMass Wu04FactorEnvelopes

open ActualNineFeedback NodeExtension Wu08OriginalPsiRecovery

noncomputable section

def lx : ℝ := lower (454/353)

def ux : ℝ := upper (454/353)

def ly : ℝ := lower (353/290)

def uy : ℝ := upper (353/290)

def lz : ℝ := lower (145/122)

def uz : ℝ := upper (145/122)

def lw : ℝ := lower (61/55)

def uw : ℝ := upper (61/55)

theorem first_log_bounds :
    lx≤x row1 ∧ x row1≤ux ∧ ly≤y row1 ∧ y row1≤uy ∧
    lz≤z row1 ∧ z row1≤uz ∧ lw≤w row1 ∧ w row1≤uw := by
  have hx := And.intro (lower_le_log (by norm_num : (1:ℝ)≤454/353)) (log_le_upper (by norm_num : (1:ℝ)≤454/353))
  have hy := And.intro (lower_le_log (by norm_num : (1:ℝ)≤353/290)) (log_le_upper (by norm_num : (1:ℝ)≤353/290))
  have hz := And.intro (lower_le_log (by norm_num : (1:ℝ)≤145/122)) (log_le_upper (by norm_num : (1:ℝ)≤145/122))
  have hw := And.intro (lower_le_log (by norm_num : (1:ℝ)≤61/55)) (log_le_upper (by norm_num : (1:ℝ)≤61/55))
  norm_num [x,y,z,w,row1] at *
  exact ⟨hx.1,hx.2,hy.1,hy.2,hz.1,hz.2,hw.1,hw.2⟩

def tripleCap : ℝ :=
  (353/100-290/100+2*(244/100))*uy+
  (2*(353/100)-290/100+244/100)*uz+(454/100-290/100)*uw-
  (244/100)*ly*lw+(353/100)*ux*uz+(220/100-290/100)*lx-2*(353/100-244/100)

def fourCap : ℝ :=
  (290/100+2*(244/100))*uz+(290/100-244/100)*uw-
  (244/100)*lz*lw+(220/100/2)*uz^2-3*(290/100-244/100)+
  (244/100+220/100)*uy*uw-2*(244/100-220/100)*ly

def costCap : ℝ := Wu04MainTail.cap*tripleCap+fourCap+207/8318750

theorem polynomials_bounded : triplePolynomial row1≤tripleCap ∧ fourPolynomial row1≤fourCap := by
  obtain ⟨hxL,hxU,hyL,hyU,hzL,hzU,hwL,hwU⟩ := first_log_bounds
  have hlx : 0≤lx := by norm_num [lx,lower,leftFactor,rightFactor,lowerLog]
  have hly : 0≤ly := by norm_num [ly,lower,leftFactor,rightFactor,lowerLog]
  have hlz : 0≤lz := by norm_num [lz,lower,leftFactor,rightFactor,lowerLog]
  have hlw : 0≤lw := by norm_num [lw,lower,leftFactor,rightFactor,lowerLog]
  have hux : 0≤ux := hlx.trans (hxL.trans hxU)
  have huy : 0≤uy := hly.trans (hyL.trans hyU)
  have hdyw := mul_le_mul hyL hwL hlw (hly.trans hyL)
  have hdxz := mul_le_mul hxU hzU (hlz.trans hzL) hux
  have hdzw := mul_le_mul hzL hwL hlw (hlz.trans hzL)
  have hdywU := mul_le_mul hyU hwU (hlw.trans hwL) huy
  have hdz2 := pow_le_pow_left₀ (hlz.trans hzL) hzU 2
  constructor
  · unfold triplePolynomial tripleCap
    norm_num only [row1] at *
    nlinarith only [hxL,hyU,hzU,hwU,hdyw,hdxz]
  · unfold fourPolynomial fourCap
    norm_num only [row1] at *
    nlinarith only [hyL,hzU,hwU,hdzw,hdywU,hdz2]

theorem complete_cap_paid : Wu04MainProducer.completeCap≤costCap := by
  have ht := mul_le_mul_of_nonneg_left polynomials_bounded.1
    (by norm_num [Wu04MainTail.cap] : 0≤Wu04MainTail.cap)
  have hf := polynomials_bounded.2
  have hu := Wu04CoupledCostProducer.first_U20_rational
  unfold Wu04MainProducer.completeCap costCap
  linarith only [ht,hf,hu]

end

end Wu04WholeCostPaid

end

section

-- Source: Wu04ThreeTail

namespace Wu04ThreeTail

open Wu2008DoubleSieve Real Set MeasureTheory LiLiuPrereqBuchstab

open SecondFunctionalFourSevenths SharpLogRecurrence JointLogTotalComparison

noncomputable section

def cap : ℝ := (1+V 2)/3

theorem fixed_seed : (1:ℝ)/2+V (3/2)-lowerLog 2/2 ≤ cap := by
  norm_num [cap,V,upperLog,lowerLog]

theorem cap_value : cap = (2743:ℝ)/4860 := by norm_num [cap,V,upperLog,lowerLog]

theorem cap_lt_main : cap < Wu04MainTail.cap := by rw [cap_value]; norm_num [Wu04MainTail.cap]

theorem log_le_half {x : ℝ} (hx : 1 ≤ x) : log x ≤ (x-1/x)/2 := by
  apply (log_upper hx).trans
  have hx0 : 0 < x := by linarith
  have hxp : 0 < x+1 := by linarith
  have he : (x-1/x)/2-upperLog x = (x-1)^3/(3*x*(x+1)) := by
    unfold upperLog
    field_simp
    ring
  have hn : 0 ≤ (x-1)^3/(3*x*(x+1)) := by positivity
  linarith only [he,hn]

def g (t : ℝ) : ℝ := 1/2+1/t-1/(2*(t-1))

def prim (t : ℝ) : ℝ := t/2+log t-log (t-1)/2

theorem g_cont : ContinuousOn g (Icc 2 3) := by
  have h₁ : ContinuousOn (fun t : ℝ => 1/t) (Icc 2 3) :=
    continuousOn_const.div continuousOn_id (fun t ht => by
      change t ≠ 0
      linarith [ht.1])
  have h₂ : ContinuousOn (fun t : ℝ => 1/(2*(t-1))) (Icc 2 3) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      (fun t ht => by
        change 2*(t-1) ≠ 0
        linarith [ht.1])
  exact (continuousOn_const.add h₁).sub h₂

theorem prim_deriv {t : ℝ} (ht : 2 ≤ t) : HasDerivAt prim (g t) t := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t-1 ≠ 0 := by linarith
  have h := (((hasDerivAt_id t).div_const 2).add (hasDerivAt_log ht0)).sub
    ((((hasDerivAt_id t).sub_const 1).log ht1).div_const 2)
  convert h using 1 <;> first | rfl | (dsimp [g]; field_simp)

theorem g_mono : MonotoneOn g (Icc 2 3) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := by linarith [hx.1]
  have hy0 : 0 < y := by linarith [hy.1]
  have hx1 : 0 < x-1 := by linarith [hx.1]
  have hy1 : 0 < y-1 := by linarith [hy.1]
  have hp : (x-2)*(y-2) ≤ 1 := by nlinarith [hx.2,hy.2,mul_nonneg (show 0≤3-x by linarith [hx.2]) (show 0≤y-2 by linarith [hy.1])]
  have he : g y-g x = (y-x)*(2-(x-2)*(y-2))/(2*x*y*(x-1)*(y-1)) := by
    unfold g
    field_simp
    ring
  have hdiff : 0 ≤ y-x := sub_nonneg.mpr hxy
  have hnum : 0 ≤ 2-(x-2)*(y-2) := by linarith
  have hn : 0 ≤ (y-x)*(2-(x-2)*(y-2))/(2*x*y*(x-1)*(y-1)) := by positivity
  linarith only [he,hn]

theorem prim_convex : ConvexOn ℝ (Icc 2 3) prim := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    (fun t ht => (prim_deriv ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (prim_deriv (interior_subset ht).1).differentiableAt.differentiableWithinAt)
  intro x hx y hy hxy
  rw [(prim_deriv (interior_subset hx).1).deriv, (prim_deriv (interior_subset hy).1).deriv]
  exact g_mono (interior_subset hx) (interior_subset hy) hxy

theorem g_integral {v : ℝ} (hv : 2 ≤ v) (hv3 : v ≤ 3) :
    (∫ t in (2:ℝ)..v, g t) = prim v-prim 2 := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => prim_deriv (by rw [uIcc_of_le hv] at ht; exact ht.1))
    ((g_cont.mono (show uIcc 2 v ⊆ Icc 2 3 by rw [uIcc_of_le hv]; exact Icc_subset_Icc le_rfl hv3)).intervalIntegrable)

theorem g_full : prim 3-prim 2 = (1:ℝ)/2+log (3/2)-log 2/2 := by
  unfold prim
  rw [log_div (by norm_num : (3:ℝ)≠0) (by norm_num : (2:ℝ)≠0)]
  norm_num
  ring

theorem history_average {v : ℝ} (hv : 2 ≤ v) (hv3 : v ≤ 3) :
    (∫ t in (2:ℝ)..v, buchstab t) ≤ (v-2)*cap := by
  have hmono := intervalIntegral.integral_mono_on (μ:=volume) hv
    (continuous_buchstab.intervalIntegrable 2 v)
    ((g_cont.mono (show uIcc 2 v ⊆ Icc 2 3 by rw [uIcc_of_le hv]; exact Icc_subset_Icc le_rfl hv3)).intervalIntegrable)
    (fun t ht => show buchstab t ≤ g t from by
      rw [buchstab_log_segment ht.1 (ht.2.trans hv3)]
      have ht0 : 0 < t := by linarith [ht.1]
      have ht1 : t-1 ≠ 0 := by linarith [ht.1]
      have h := div_le_div_of_nonneg_right
        (add_le_add_left (log_le_half (show 1 ≤ t-1 by linarith [ht.1])) 1) ht0.le
      calc
        _ ≤ (1+(t-1-1/(t-1))/2)/t := by simpa only [add_comm] using h
        _ = g t := by unfold g; field_simp; ring)
  rw [g_integral hv hv3] at hmono
  have hconv := prim_convex.2 (show (2:ℝ)∈Icc 2 3 by norm_num)
    (show (3:ℝ)∈Icc 2 3 by norm_num)
    (show 0≤3-v by linarith) (show 0≤v-2 by linarith) (show 3-v+(v-2)=1 by ring)
  simp only [smul_eq_mul] at hconv
  have he : (3-v)*2+(v-2)*3=v := by ring
  rw [he] at hconv
  have hfull : prim 3-prim 2 ≤ cap := by
    rw [g_full]
    have hu := log_le_V (by norm_num : (1:ℝ)≤3/2)
    have hl := log_lower (by norm_num : (1:ℝ)≤2)
    linarith only [hu,hl,fixed_seed]
  have hmul := mul_le_mul_of_nonneg_left hfull (show 0≤v-2 by linarith)
  nlinarith only [hmono,hconv,hmul]

theorem seed {u : ℝ} (hu : 3 ≤ u) (hu4 : u ≤ 4) : buchstab u ≤ cap := by
  have he := buchstab_increment (v:=3) (by norm_num) hu
  have hi := history_average (v:=u-1) (by linarith) (by linarith)
  have hb : 3*buchstab 3 ≤ 3*cap := by
    rw [buchstab_log_segment (by norm_num) le_rfl]
    have h := log_le_V (by norm_num : (1:ℝ)≤2)
    norm_num only [show (3:ℝ)-1=2 by norm_num]
    unfold cap
    linarith only [h]
  norm_num only [show (3:ℝ)-1=2 by norm_num] at he
  have hmul : u*buchstab u ≤ u*cap := by nlinarith only [he,hi,hb]
  exact (mul_le_mul_iff_right₀ (show 0<u by linarith)).mp hmul

theorem continuation_step {c v : ℝ} (hv : 4 ≤ v)
    (hh : ∀ t : ℝ, 3 ≤ t → t ≤ v → buchstab t ≤ c)
    {u : ℝ} (hvu : v ≤ u) (hu : u ≤ v+1) : buchstab u ≤ c := by
  have hi := intervalIntegral.integral_mono_on (μ:=volume) (show v-1≤u-1 by linarith)
    (continuous_buchstab.intervalIntegrable (v-1) (u-1))
    (intervalIntegrable_const (c:=c))
    (fun t ht => hh t (by linarith [ht.1]) (by linarith [ht.2]))
  rw [intervalIntegral.integral_const] at hi
  simp only [smul_eq_mul] at hi
  have he := buchstab_increment (by linarith : 2≤v) hvu
  have hb := mul_le_mul_of_nonneg_left (hh v (by linarith) le_rfl) (by linarith : 0≤v)
  have hmul : u*buchstab u ≤ u*c := by nlinarith only [hi,he,hb]
  exact (mul_le_mul_iff_right₀ (by linarith : 0<u)).mp hmul

theorem tail_prefix (n : ℕ) : ∀ u : ℝ, 3≤u → u≤(n:ℝ)+4 → buchstab u≤cap := by
  induction n with
  | zero => simpa using fun u hu hu4 => seed (u:=u) hu hu4
  | succ n ih =>
    intro u hu hub
    by_cases hn : u≤(n:ℝ)+4
    · exact ih u hu hn
    · apply continuation_step (v:=(n:ℝ)+4) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) ih (le_of_not_ge hn)
      push_cast at hub
      linarith

theorem buchstab_le {u : ℝ} (hu : 3≤u) : buchstab u≤cap := by
  obtain ⟨n,hn⟩ := exists_nat_gt u
  exact tail_prefix n u hu (by linarith)

end

end Wu04ThreeTail

end

section

-- Source: Wu04ThreeMass

namespace Wu04ThreeMass

open Wu2008DoubleSieve Real Set MeasureTheory

open SecondFunctionalParameters SecondFunctionalPositive SecondFunctionalFourSevenths

open SecondFunctionalGeometricMass SecondFunctionalJointTail

open SecondFunctionalGeometricMass.Elementary

open SharpLogRecurrence JointLogTotalComparison Wu04FullPsiMass

noncomputable section

theorem third_argument {phi : ℝ} (hphi : 2≤phi) {t : Fin 3 → ℝ}
    (ht : t ∈ LowerTripleContinuous.D (1/row1.S) (1/row1.kappa1)
      (1/row1.kappa2) (1/row1.kappa3) (1/row1.s) 2) :
    (3801:ℝ)/1100 ≤ (phi-(t 0+t 1+t 2))/t 1 := by
  have hs := ht
  change 1/row1.S≤t 0 ∧ t 0≤1/row1.kappa1 ∧ 1/row1.S≤t 1 ∧
    t 1≤1/row1.kappa1 ∧ 1/row1.kappa3≤t 2 ∧ t 2≤1/row1.s ∧ t 0≤t 1 ∧ t 1≤t 2 at hs
  norm_num only [row1] at hs
  obtain ⟨h0,h0',h1,h1',h2,h2',_,_⟩ := hs
  have hp : 0<t 1 := by linarith
  apply (le_div_iff₀ hp).2
  linarith

theorem third_kernel {phi : ℝ} (hphi : 2≤phi) :
    LowerTripleContinuous.K (1/row1.S) (1/row1.kappa1) (1/row1.kappa2)
      (1/row1.kappa3) (1/row1.s) 2 phi ≤ Wu04ThreeTail.cap*lowerMass row1 2 := by
  have hsub := LowerTripleContinuous.D_subset_cube (original_compact 0) 2
  have hw := geometricWeight_integrable 1 hsub
  have hk := LowerTripleContinuous.K_integrable (original_compact 0) 2 phi
  change (∫ t in _, LowerTripleContinuous.G phi t*continuousDensity t) ≤
    Wu04ThreeTail.cap*∫ t in _, geometricWeight 1 t
  rw [← integral_const_mul]
  apply setIntegral_mono_on hk (hw.const_mul _) (LowerTripleContinuous.D_measurable _ _ _ _ _ 2)
  intro t ht
  have hc := hsub ht
  rw [LowerTripleContinuous.G_cube_literal hphi hc]
  have hp : 0<t 1 := by linarith [(hc 1 (mem_univ 1)).1]
  have hb := Wu04ThreeTail.buchstab_le (show 3≤(phi-(t 0+t 1+t 2))/t 1 by
    have h := third_argument hphi ht
    linarith)
  calc
    _ ≤ (Wu04ThreeTail.cap/t 1)*continuousDensity t :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb hp.le) (continuousDensity_nonneg hc)
    _ = _ := by unfold geometricWeight; ring

theorem third_mass_exact : lowerMass row1 2 =
    w row1*(row1.S-row1.kappa1*(1+x row1)) := by
  rw [OriginalBlocks.lowerMass_two_blocks row1 (original_mother 0) (original_s_ge_two 0),
    FullReduction.selectedOrderedMass_eq_log (1:Fin 2)
      (by norm_num [row1] : 0<1/row1.S) (by norm_num [row1] : 1/row1.S≤1/row1.kappa1)]
  norm_num only [Fin.val_one,Nat.factorial,Nat.cast_one,one_mul,div_one]
  rw [logMoment_zero_eq 1 (by norm_num [row1] : 0<1/row1.S)
    (by norm_num [row1] : 1/row1.S≤1/row1.kappa1)]
  unfold elementaryMomentZero x w
  simp only [momentPolynomial,Nat.factorial,Nat.cast_one,mul_one,one_div_one_div]
  simp only [one_div,div_inv_eq_mul]
  ring

def massLower : ℝ := Wu04WholeCostPaid.lw*(row1.S-row1.kappa1*(1+Wu04WholeCostPaid.ux))

theorem third_mass_paid : massLower≤lowerMass row1 2 := by
  rw [third_mass_exact]
  obtain ⟨_,hxu,_,_,_,_,hwl,_⟩ := Wu04WholeCostPaid.first_log_bounds
  have hw0 : 0≤Wu04WholeCostPaid.lw := by
    norm_num [Wu04WholeCostPaid.lw,Wu04FactorEnvelopes.lower,
      Wu04FactorEnvelopes.leftFactor,Wu04FactorEnvelopes.rightFactor,lowerLog]
  have ha0 : 0≤row1.S-row1.kappa1*(1+Wu04WholeCostPaid.ux) := by
    norm_num [row1,Wu04WholeCostPaid.ux,Wu04FactorEnvelopes.upper,
      Wu04FactorEnvelopes.leftFactor,Wu04FactorEnvelopes.rightFactor,V,lowerLog,upperLog]
  have ha : row1.S-row1.kappa1*(1+Wu04WholeCostPaid.ux) ≤ row1.S-row1.kappa1*(1+x row1) := by
    norm_num only [row1] at *
    linarith only [hxu]
  exact mul_le_mul hwl ha ha0 (hw0.trans hwl)

def gain : ℝ := (Wu04MainTail.cap-Wu04ThreeTail.cap)*massLower

end

end Wu04ThreeMass

end

section

-- Source: Wu04ThreeCost

namespace Wu04ThreeCost

open Wu2008DoubleSieve Wu04ThreeMass

open SecondFunctionalParameters SecondFunctionalPositive SecondFunctionalFourSevenths

open SecondFunctionalGeometricMass SecondFunctionalJointTail

open ActualNineFeedback NodeExtension Wu08OriginalPsiRecovery

open scoped BigOperators

noncomputable section

def jointCap : ℝ := Wu04MainProducer.jointCap-gain

def costCap : ℝ := Wu04WholeCostPaid.costCap-gain

theorem lower_sum {phi : ℝ} (hphi : 2≤phi) :
    (∑ j : Fin 6, LowerTripleContinuous.K (1/row1.S) (1/row1.kappa1) (1/row1.kappa2)
      (1/row1.kappa3) (1/row1.s) j phi) ≤
      Wu04MainTail.cap*(∑ j : Fin 6, lowerMass row1 j)-gain := by
  have hs := Finset.sum_le_sum (s:=Finset.univ.erase (2:Fin 6))
    (fun j _ => Wu04MainCost.first_lower_mass j hphi)
  have h2 := third_kernel hphi
  have hm := mul_le_mul_of_nonneg_left third_mass_paid (sub_nonneg.mpr Wu04ThreeTail.cap_lt_main.le)
  have hK := Finset.sum_erase_add (Finset.univ : Finset (Fin 6))
    (fun j => LowerTripleContinuous.K (1/row1.S) (1/row1.kappa1) (1/row1.kappa2)
      (1/row1.kappa3) (1/row1.s) j phi) (Finset.mem_univ (2:Fin 6))
  have hM := Finset.sum_erase_add (Finset.univ : Finset (Fin 6))
    (fun j => Wu04MainTail.cap*lowerMass row1 j) (Finset.mem_univ (2:Fin 6))
  simp only [← Finset.mul_sum] at hs hM
  unfold gain
  nlinarith only [hs,h2,hm,hK,hM]

theorem kernel_paid {phi : ℝ} (hphi : 2≤phi) : SecondFunctionalCoupled.kernel row1 phi≤jointCap := by
  have hl := lower_sum hphi
  have hf := Finset.sum_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin 4))) =>
    four_mass_bound row1 (original_mother 0) (original_s_ge_two 0) phi j)
  have hh := Wu04CoupledCostProducer.original_high_le_U20 0 phi
  change Wu04HighCoupledSupport.highKernel row1 phi≤Wu04HighCoupledSupport.U20 row1 at hh
  unfold SecondFunctionalCoupled.kernel jointCap Wu04MainProducer.jointCap
    Wu04HighCoupledSupport.highKernel at *
  linarith only [hl,hf,hh]

theorem complete_cost_paid : coupledCostMass row1≤costCap := by
  have hc : coupledCostMass row1≤Wu04MainProducer.omegaCap+jointCap := by
    apply original_cost_of_pointwise
    · intro phi hphi
      exact Wu04MainCost.first_omega hphi
    · intro phi hphi
      exact kernel_paid hphi
  have he := Wu04MainProducer.complete_cap_identity
  have hb := Wu04WholeCostPaid.complete_cap_paid
  unfold jointCap costCap at *
  linarith only [hc,he,hb]

theorem actual {δ : ℝ} (hd : 0<δ) (hh : δ≤1/10) :
    (239555:ℝ)/5000000-2*costCap/(5*(1-2*δ))+
      coupledFeedback row1 (actualNine δ)≤wuImprovementLimit true δ row1.s := by
  have h := original_logs_actual_lower (coupledRow_geometry 0) hd hh
  change classicalNumerator row1/5-2*coupledCostMass row1/(5*(1-2*δ))+
    coupledFeedback row1 (actualNine δ)≤wuImprovementLimit true δ row1.s at h
  have hc := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left complete_cost_paid (by norm_num : (0:ℝ)≤2))
    (show 0≤5*(1-2*δ) by linarith)
  have hb := Wu04WholeReversePaid.first_classical
  linarith only [h,hc,hb]

end

end Wu04ThreeCost

end

section

-- Source: Wu04RecoverRectangle

namespace Wu04RecoverRectangle

open Wu2008DoubleSieve Set MeasureTheory Real

open SecondFunctionalParameters SecondFunctionalPositive SecondFunctionalFourSevenths

open SecondFunctionalJointTail SecondFunctionalGeometricMass

open SharpLogRecurrence JointLogTotalComparison

noncomputable section

open Classical

def a : ℝ := 1/row1.S

def b : ℝ := 1/row1.kappa1

def c : ℝ := 1/row1.kappa2

def f : ℝ := 1/row1.s

def r : ℝ := (2-b-f)/4

def R : Set (Fin 3 → ℝ) := continuousRectangle ![a,b,c] ![b,r,f]

theorem endpoint_geometry : 0<a ∧ a≤b ∧ b<r ∧ r<c ∧ c≤f := by
  norm_num [a,b,c,f,r,row1]

theorem R_literal {t : Fin 3 → ℝ} : t∈R ↔
    a≤t 0 ∧ t 0≤b ∧ b≤t 1 ∧ t 1≤r ∧ c≤t 2 ∧ t 2≤f := by
  simp only [R,continuousRectangle,mem_pi,mem_univ,forall_const,Fin.forall_fin_succ,
    Fin.forall_fin_zero,and_true,Matrix.cons_val_zero,Matrix.cons_val_succ,mem_Icc]
  tauto

theorem R_measurable : MeasurableSet R := by
  unfold R continuousRectangle
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

theorem R_subset : R ⊆ LowerTripleContinuous.D (1/row1.S) (1/row1.kappa1)
    (1/row1.kappa2) (1/row1.kappa3) (1/row1.s) 3 := by
  intro t ht
  obtain ⟨h0,h0',h1,h1',h2,h2'⟩ := R_literal.mp ht
  change a≤t 0 ∧ t 0≤b ∧ b≤t 1 ∧ t 1≤c ∧ c≤t 2 ∧ t 2≤f ∧ t 0≤t 1 ∧ t 1≤t 2
  have hrc := endpoint_geometry.2.2.2.1.le
  exact ⟨h0,h0',h1,h1'.trans hrc,h2,h2',h0'.trans h1,(h1'.trans hrc).trans h2⟩

theorem R_argument {phi : ℝ} (hphi : 2≤phi) {t : Fin 3 → ℝ} (ht : t∈R) :
    3≤(phi-(t 0+t 1+t 2))/t 1 := by
  obtain ⟨_,h0,h1,h1',_,h2⟩ := R_literal.mp ht
  have hb : 0<b := by norm_num [b,row1]
  apply (le_div_iff₀ (hb.trans_le h1)).2
  unfold r at h1'
  linarith

theorem R_mass_exact : geometricMass 1 R = log (b/a)*(1/b-1/r)*log (f/c) := by
  exact triple_rectangle_mass endpoint_geometry.1
    (endpoint_geometry.1.trans_le endpoint_geometry.2.1)
    (by norm_num [c,row1]) endpoint_geometry.2.1 endpoint_geometry.2.2.1.le
    endpoint_geometry.2.2.2.2

def massLower : ℝ := Wu04FactorEnvelopes.lower (b/a)*(1/b-1/r)*Wu04FactorEnvelopes.lower (f/c)

theorem R_mass_paid : massLower≤geometricMass 1 R := by
  rw [R_mass_exact]
  have hx := Wu04FactorEnvelopes.lower_le_log (by norm_num [a,b,row1] : 1≤b/a)
  have hz := Wu04FactorEnvelopes.lower_le_log (by norm_num [c,f,row1] : 1≤f/c)
  have hx0 : 0≤Wu04FactorEnvelopes.lower (b/a) := by
    norm_num [a,b,row1,Wu04FactorEnvelopes.lower,
      Wu04FactorEnvelopes.leftFactor,Wu04FactorEnvelopes.rightFactor,lowerLog]
  have hz0 : 0≤Wu04FactorEnvelopes.lower (f/c) := by
    norm_num [c,f,row1,Wu04FactorEnvelopes.lower,
      Wu04FactorEnvelopes.leftFactor,Wu04FactorEnvelopes.rightFactor,lowerLog]
  have hd : 0≤1/b-1/r := by norm_num [b,r,f,row1]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hx hd) hz hz0 (mul_nonneg (hx0.trans hx) hd)

theorem subdomain_payment (j : Fin 6) {E : Set (Fin 3 → ℝ)} (hE : MeasurableSet E)
    (hsub : E ⊆ LowerTripleContinuous.D (1/row1.S) (1/row1.kappa1)
      (1/row1.kappa2) (1/row1.kappa3) (1/row1.s) j)
    {phi : ℝ} (hphi : 2≤phi)
    (harg : ∀ t∈E, 3≤(phi-(t 0+t 1+t 2))/t 1) :
    LowerTripleContinuous.K (1/row1.S) (1/row1.kappa1) (1/row1.kappa2)
      (1/row1.kappa3) (1/row1.s) j phi ≤ Wu04MainTail.cap*lowerMass row1 j-
        (Wu04MainTail.cap-Wu04ThreeTail.cap)*geometricMass 1 E := by
  have hc := LowerTripleContinuous.D_subset_cube (original_compact 0) j
  have hw := geometricWeight_integrable 1 hc
  have hi := (hw.const_mul Wu04MainTail.cap).sub
    ((hw.indicator hE).const_mul (Wu04MainTail.cap-Wu04ThreeTail.cap))
  have hm := setIntegral_mono_on (LowerTripleContinuous.K_integrable (original_compact 0) j phi)
    hi (LowerTripleContinuous.D_measurable _ _ _ _ _ j) (fun t ht => by
      have htC := hc ht
      have hp : 0<t 1 := by linarith [(htC 1 (mem_univ 1)).1]
      rw [LowerTripleContinuous.G_cube_literal hphi htC]
      simp only [Pi.sub_apply]
      by_cases he : t∈E
      · rw [indicator_of_mem he]
        have hb := Wu04ThreeTail.buchstab_le (harg t he)
        have hb' := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb hp.le)
          (continuousDensity_nonneg htC)
        calc
          _ ≤ Wu04ThreeTail.cap / t 1 * continuousDensity t := hb'
          _ = _ := by unfold geometricWeight; ring
      · rw [indicator_of_notMem he, mul_zero, sub_zero]
        have hg := Wu04MainCost.first_lower_gate j ht
        have harg' : 1/Wu04MainTail.cap≤(phi-(t 0+t 1+t 2))/t 1 := by
          apply (le_div_iff₀ hp).2
          linarith only [hg,hphi]
        have hh := mul_le_mul_of_nonneg_left harg' (by norm_num [Wu04MainTail.cap] : 0≤Wu04MainTail.cap)
        have hb := Wu04MainTail.buchstab_le (show 1≤Wu04MainTail.cap*((phi-(t 0+t 1+t 2))/t 1) by
          norm_num [Wu04MainTail.cap] at hh ⊢
          exact hh)
        calc
          _ ≤ (Wu04MainTail.cap/t 1)*continuousDensity t :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb hp.le) (continuousDensity_nonneg htC)
          _ = _ := by unfold geometricWeight; ring)
  change E ⊆ LowerTripleContinuous.D (1/(parameters 0).S) (1/(parameters 0).kappa1)
    (1/(parameters 0).kappa2) (1/(parameters 0).kappa3) (1/(parameters 0).s) j at hsub
  simp only [Pi.sub_apply] at hm
  rw [integral_sub (hw.const_mul _) ((hw.indicator hE).const_mul _),
    integral_const_mul,integral_const_mul,setIntegral_indicator hE,inter_eq_right.mpr hsub] at hm
  exact hm

def gain : ℝ := (Wu04MainTail.cap-Wu04ThreeTail.cap)*massLower

theorem fourth_kernel {phi : ℝ} (hphi : 2≤phi) :
    LowerTripleContinuous.K (1/row1.S) (1/row1.kappa1) (1/row1.kappa2)
      (1/row1.kappa3) (1/row1.s) 3 phi ≤ Wu04MainTail.cap*lowerMass row1 3-gain := by
  have hk := subdomain_payment 3 R_measurable R_subset hphi (fun _ ht => R_argument hphi ht)
  have hm := mul_le_mul_of_nonneg_left R_mass_paid (sub_nonneg.mpr Wu04ThreeTail.cap_lt_main.le)
  unfold gain
  linarith only [hk,hm]

end

end Wu04RecoverRectangle

end

section

-- Source: Wu04RecoverCost

namespace Wu04RecoverCost

open Wu2008DoubleSieve Set MeasureTheory

open SecondFunctionalParameters SecondFunctionalPositive SecondFunctionalFourSevenths

open SecondFunctionalGeometricMass SecondFunctionalJointTail

open ActualNineFeedback NodeExtension Wu08OriginalPsiRecovery

open scoped BigOperators

noncomputable section

def jointCap : ℝ := Wu04ThreeCost.jointCap-Wu04RecoverRectangle.gain

def costCap : ℝ := Wu04ThreeCost.costCap-Wu04RecoverRectangle.gain

theorem lower_sum {phi : ℝ} (hphi : 2≤phi) :
    (∑ j : Fin 6, LowerTripleContinuous.K (1/row1.S) (1/row1.kappa1) (1/row1.kappa2)
      (1/row1.kappa3) (1/row1.s) j phi) ≤
      Wu04MainTail.cap*(∑ j : Fin 6, lowerMass row1 j)-Wu04ThreeMass.gain-Wu04RecoverRectangle.gain := by
  classical
  have hp (j : Fin 6) : LowerTripleContinuous.K (1/row1.S) (1/row1.kappa1) (1/row1.kappa2)
      (1/row1.kappa3) (1/row1.s) j phi ≤ Wu04MainTail.cap*lowerMass row1 j -
      (if j=2 then Wu04ThreeMass.gain else 0) - (if j=3 then Wu04RecoverRectangle.gain else 0) := by
    by_cases h2 : j=2
    · subst j
      simp only [ite_true, show (2:Fin 6)≠3 by decide, ite_false, sub_zero]
      have hk := Wu04ThreeMass.third_kernel hphi
      have hm := mul_le_mul_of_nonneg_left Wu04ThreeMass.third_mass_paid
        (sub_nonneg.mpr Wu04ThreeTail.cap_lt_main.le)
      unfold Wu04ThreeMass.gain
      nlinarith only [hk,hm]
    · by_cases h3 : j=3
      · subst j
        simpa using Wu04RecoverRectangle.fourth_kernel hphi
      · simpa [h2,h3] using Wu04MainCost.first_lower_mass j hphi
  have h := Finset.sum_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin 6))) => hp j)
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using h

theorem kernel_paid {phi : ℝ} (hphi : 2≤phi) : SecondFunctionalCoupled.kernel row1 phi≤jointCap := by
  have hl := lower_sum hphi
  have hf := Finset.sum_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin 4))) =>
    four_mass_bound row1 (original_mother 0) (original_s_ge_two 0) phi j)
  have hh := Wu04CoupledCostProducer.original_high_le_U20 0 phi
  change Wu04HighCoupledSupport.highKernel row1 phi≤Wu04HighCoupledSupport.U20 row1 at hh
  unfold SecondFunctionalCoupled.kernel jointCap Wu04ThreeCost.jointCap Wu04MainProducer.jointCap
    Wu04HighCoupledSupport.highKernel at *
  linarith only [hl,hf,hh]

theorem complete_cost_paid : coupledCostMass row1≤costCap := by
  have hc : coupledCostMass row1≤Wu04MainProducer.omegaCap+jointCap := by
    apply original_cost_of_pointwise
    · intro phi hphi
      exact Wu04MainCost.first_omega hphi
    · intro phi hphi
      exact kernel_paid hphi
  have he := Wu04MainProducer.complete_cap_identity
  have hb := Wu04WholeCostPaid.complete_cap_paid
  unfold jointCap costCap Wu04ThreeCost.jointCap Wu04ThreeCost.costCap at *
  linarith only [hc,he,hb]

theorem actual {δ : ℝ} (hd : 0<δ) (hh : δ≤1/10) :
    (239555:ℝ)/5000000-2*costCap/(5*(1-2*δ))+
      coupledFeedback row1 (actualNine δ)≤wuImprovementLimit true δ row1.s := by
  have h := original_logs_actual_lower (coupledRow_geometry 0) hd hh
  change classicalNumerator row1/5-2*coupledCostMass row1/(5*(1-2*δ))+
    coupledFeedback row1 (actualNine δ)≤wuImprovementLimit true δ row1.s at h
  have hc := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left complete_cost_paid (by norm_num : (0:ℝ)≤2))
    (show 0≤5*(1-2*δ) by linarith)
  have hb := Wu04WholeReversePaid.first_classical
  linarith only [h,hc,hb]

end

end Wu04RecoverCost

end

section

-- Source: Wu04RecoverGamma

namespace Wu04RecoverGamma

open Wu2008DoubleSieve Set MeasureTheory Real

open SecondFunctionalParameters SecondFunctionalGeometricMass SecondFunctionalJointTail

open SharpLogRecurrence JointLogTotalComparison

noncomputable section

def lo : ℝ := 1/row1.kappa1

def hi : ℝ := 1/row1.kappa3

def r : ℝ := (2-hi)/5

def d : ℝ := Wu04MainTail.cap-Wu04ThreeTail.cap

theorem geometry : 1/10≤ lo ∧ 0<lo ∧ lo<r ∧ r<hi ∧ hi=25/61 := by
  norm_num [lo,hi,r,row1]

theorem d_pos : 0<d := sub_pos.mpr Wu04ThreeTail.cap_lt_main

def W := Omega3ElementaryRegularity.extension

def D (phi a b c : ℝ) : ℝ := Wu04MainTail.cap*W a b c-omega3XIntegralKernelExtension phi a b c

theorem W_cont : Continuous (fun p : ℝ × ℝ × ℝ => W p.1 p.2.1 p.2.2) :=
  Omega3ElementaryRegularity.extension_continuous

theorem D_cont (phi : ℝ) : Continuous (fun p : ℝ × ℝ × ℝ => D phi p.1 p.2.1 p.2.2) := by
  have hB : Continuous (fun p : ℝ × ℝ × ℝ => omega3XIntegralKernelExtension phi p.1 p.2.1 p.2.2) :=
    omega3XIntegralKernelExtension_continuous.comp
      (f := fun p : ℝ × ℝ × ℝ => (phi,p.1,p.2.1,p.2.2))
      (show Continuous (fun p : ℝ × ℝ × ℝ => (phi,p.1,p.2.1,p.2.2)) by fun_prop)
  have hW : Continuous (fun p : ℝ × ℝ × ℝ => Wu04MainTail.cap * W p.1 p.2.1 p.2.2) :=
    W_cont.const_mul Wu04MainTail.cap
  exact hW.sub hB

theorem D_nonneg {phi a b c : ℝ} (hp : 2≤ phi)
    (ha : a∈Icc lo hi) (hb : b∈Icc lo hi) (hc : c∈Icc lo hi) : 0≤ D phi a b c := by
  have h := Wu04MainCost.omega_kernel hp (geometry.2.2.2.2 ▸ ha.2)
    (geometry.2.2.2.2 ▸ hb.2) (geometry.2.2.2.2 ▸ hc.2)
    (geometry.2.1.trans_le ha.1) (geometry.2.1.trans_le hb.1) (geometry.2.1.trans_le hc.1)
  unfold D W
  rw [Omega3ElementaryRegularity.extension_eq (geometry.1.trans ha.1) (geometry.1.trans hb.1)
      (geometry.1.trans hc.1), omega3XIntegralKernelExtension_eq
      (geometry.1.trans ha.1) (geometry.1.trans hb.1) (geometry.1.trans hc.1)]
  linarith only [h]

theorem small_argument {phi a b c : ℝ} (hp : 2≤ phi) (ha : a≤ b)
    (hb0 : 0<b) (hb : b≤ r) (hc : c≤ hi) : 3≤(phi-a-b-c)/b := by
  apply (le_div_iff₀ hb0).2
  unfold r at hb
  linarith

theorem D_small {phi a b c : ℝ} (hp : 2≤ phi) (ha : a∈Icc lo r)
    (hb : b∈Icc a r) (hc : c∈Icc r hi) : d*W a b c≤ D phi a b c := by
  have ha0 := geometry.2.1.trans_le ha.1
  have hb0 := ha0.trans_le hb.1
  have hc0 := (geometry.2.1.trans geometry.2.2.1).trans_le hc.1
  have h := div_le_div_of_nonneg_right
    (Wu04ThreeTail.buchstab_le (small_argument hp hb.1 hb0 hb.2 hc.2))
    (show 0≤ a*b^2*c by positivity)
  unfold D W d
  rw [Omega3ElementaryRegularity.extension_eq (geometry.1.trans ha.1)
      ((geometry.1.trans ha.1).trans hb.1) ((geometry.1.trans geometry.2.2.1.le).trans hc.1),
    omega3XIntegralKernelExtension_eq (geometry.1.trans ha.1)
      ((geometry.1.trans ha.1).trans hb.1) ((geometry.1.trans geometry.2.2.1.le).trans hc.1)]
  unfold omega3XIntegralKernel
  simp only [div_eq_mul_inv] at h ⊢
  nlinarith only [h]

theorem subinterval {F : ℝ→ℝ} {a b c e : ℝ} (hc : c≤ a) (hab : a≤ b) (he : b≤ e)
    (hn : ∀ x∈Icc c e, 0≤ F x) (hf : IntervalIntegrable F volume c e) :
    (∫ x in a..b, F x)≤∫ x in c..e, F x := by
  apply intervalIntegral.integral_mono_interval hc hab he _ hf
  exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall
    (fun x hx => hn x ⟨hx.1.le,hx.2⟩))

def inner (phi a b : ℝ) : ℝ := ∫ c in b..hi, D phi a b c

def middle (phi a : ℝ) : ℝ := ∫ b in a..hi, inner phi a b

def blockInner (a b : ℝ) : ℝ := ∫ c in r..hi, W a b c

def blockMiddle (a : ℝ) : ℝ := ∫ b in a..r, blockInner a b

theorem inner_cont (phi : ℝ) : Continuous (fun p : ℝ×ℝ => inner phi p.1 p.2) := by
  have h : Continuous (fun p : (ℝ×ℝ)×ℝ => (p.1.1,p.1.2,p.2)) :=
    continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  have hKernel : Continuous (fun p : (ℝ × ℝ) × ℝ => D phi p.1.1 p.1.2 p.2) := by
    simpa only [Function.comp_def, Prod.fst, Prod.snd] using
      (Continuous.comp (g := fun p : ℝ × ℝ × ℝ => D phi p.1 p.2.1 p.2.2)
        (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.1.2,p.2)) (D_cont phi) h)
  exact Omega3ElementaryRegularity.continuous_moving
    (f := fun (p : ℝ×ℝ) c => D phi p.1 p.2 c) hKernel continuous_snd continuous_const

theorem middle_cont (phi : ℝ) : Continuous (middle phi) := by
  exact Omega3ElementaryRegularity.continuous_moving (inner_cont phi) continuous_id continuous_const

theorem blockInner_cont : Continuous (fun p : ℝ×ℝ => blockInner p.1 p.2) := by
  have h : Continuous (fun p : (ℝ×ℝ)×ℝ => (p.1.1,p.1.2,p.2)) :=
    continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  have hKernel : Continuous (fun p : (ℝ × ℝ) × ℝ => W p.1.1 p.1.2 p.2) := by
    simpa only [Function.comp_def, Prod.fst, Prod.snd] using
      (Continuous.comp (g := fun p : ℝ × ℝ × ℝ => W p.1 p.2.1 p.2.2)
        (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.1.2,p.2)) W_cont h)
  exact Omega3ElementaryRegularity.continuous_moving
    (f := fun (p : ℝ×ℝ) c => W p.1 p.2 c) hKernel continuous_const continuous_const

theorem blockMiddle_cont : Continuous blockMiddle :=
  Omega3ElementaryRegularity.continuous_moving blockInner_cont continuous_id continuous_const

theorem inner_nonneg {phi a b : ℝ} (hp : 2≤ phi) (ha : a∈Icc lo hi)
    (hb : b∈Icc a hi) : 0≤ inner phi a b := by
  apply intervalIntegral.integral_nonneg hb.2
  intro c hc
  exact D_nonneg hp ha ⟨ha.1.trans hb.1,hb.2⟩ ⟨(ha.1.trans hb.1).trans hc.1,hc.2⟩

theorem middle_nonneg {phi a : ℝ} (hp : 2≤ phi) (ha : a∈Icc lo hi) : 0≤ middle phi a :=
  intervalIntegral.integral_nonneg ha.2 (fun _ hb => inner_nonneg hp ha hb)

theorem inner_paid {phi a b : ℝ} (hp : 2≤ phi) (ha : a∈Icc lo r) (hb : b∈Icc a r) :
    d*blockInner a b≤ inner phi a b := by
  have embed : Continuous (fun c : ℝ => (a,b,c)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hiD : Continuous (fun c => D phi a b c) := by
    simpa only [Function.comp_def, Prod.fst, Prod.snd] using
      (Continuous.comp (f := fun c : ℝ => (a,b,c))
        (g := fun p : ℝ × ℝ × ℝ => D phi p.1 p.2.1 p.2.2) (D_cont phi) embed)
  have hiW : Continuous (fun c => W a b c) := by
    simpa only [Function.comp_def, Prod.fst, Prod.snd] using
      (Continuous.comp (f := fun c : ℝ => (a,b,c))
        (g := fun p : ℝ × ℝ × ℝ => W p.1 p.2.1 p.2.2) W_cont embed)
  have h1 : d*blockInner a b≤∫ c in r..hi, D phi a b c := by
    unfold blockInner
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on geometry.2.2.2.1.le
      ((hiW.const_mul d).intervalIntegrable _ _) (hiD.intervalIntegrable _ _)
      (fun _ hc => D_small hp ha hb hc)
  exact h1.trans (subinterval hb.2 geometry.2.2.2.1.le le_rfl
    (fun c hc => D_nonneg hp ⟨ha.1,ha.2.trans geometry.2.2.2.1.le⟩
      ⟨ha.1.trans hb.1,hb.2.trans geometry.2.2.2.1.le⟩
      ⟨(ha.1.trans hb.1).trans hc.1,hc.2⟩) (hiD.intervalIntegrable _ _))

theorem middle_paid {phi a : ℝ} (hp : 2≤ phi) (ha : a∈Icc lo r) :
    d*blockMiddle a≤ middle phi a := by
  have embed : Continuous (fun b : ℝ => (a,b)) :=
    continuous_const.prodMk continuous_id
  have hiI : Continuous (inner phi a) := by
    simpa only [Function.comp_def, Prod.fst, Prod.snd] using
      (Continuous.comp (f := fun b : ℝ => (a,b))
        (g := fun p : ℝ × ℝ => inner phi p.1 p.2) (inner_cont phi) embed)
  have hiB : Continuous (blockInner a) := by
    simpa only [Function.comp_def, Prod.fst, Prod.snd] using
      (Continuous.comp (f := fun b : ℝ => (a,b))
        (g := fun p : ℝ × ℝ => blockInner p.1 p.2) blockInner_cont embed)
  have h1 : d*blockMiddle a≤∫ b in a..r, inner phi a b := by
    unfold blockMiddle
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ha.2
      ((hiB.const_mul d).intervalIntegrable _ _) (hiI.intervalIntegrable _ _)
      (fun _ hb => inner_paid hp ha hb)
  exact h1.trans (subinterval le_rfl ha.2 geometry.2.2.2.1.le
    (fun _ hb => inner_nonneg hp ⟨ha.1,ha.2.trans geometry.2.2.2.1.le⟩ hb)
    (hiI.intervalIntegrable _ _))

theorem deficit_paid {phi : ℝ} (hp : 2≤ phi) :
    d*(∫ a in lo..r, blockMiddle a)≤∫ a in lo..hi, middle phi a := by
  have h1 : d*(∫ a in lo..r, blockMiddle a)≤∫ a in lo..r, middle phi a := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on geometry.2.2.1.le
      ((blockMiddle_cont.const_mul d).intervalIntegrable _ _) ((middle_cont phi).intervalIntegrable _ _)
      (fun _ ha => middle_paid hp ha)
  exact h1.trans (subinterval le_rfl geometry.2.2.1.le geometry.2.2.2.1.le
    (fun _ ha => middle_nonneg hp ha) ((middle_cont phi).intervalIntegrable _ _))

end

end Wu04RecoverGamma

end

section

-- Source: Wu04RecoverGammaMass

namespace Wu04RecoverGammaMass

open Wu2008DoubleSieve Wu04RecoverGamma Set MeasureTheory Real

open SecondFunctionalParameters SecondFunctionalGeometricMass SecondFunctionalJointTail

open SharpLogRecurrence JointLogTotalComparison

noncomputable section

theorem invsq_integral {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    (∫ t in a..b, (1:ℝ)/t^2)=1/a-1/b := by
  simpa [FullReduction.logMoment, Elementary.elementaryMomentZero, Elementary.momentPolynomial] using
    Elementary.logMoment_zero_eq 0 ha hab

theorem invsq_integrable {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    IntervalIntegrable (fun t : ℝ => (1:ℝ)/t^2) volume a b := by
  simpa only [pow_zero] using Elementary.logPower_intervalIntegrable 0 ha hab

theorem blockInner_exact {a b : ℝ} (ha : lo≤a) (hb : lo≤b) :
    blockInner a b=log (hi/r)/a/b^2 := by
  unfold blockInner
  have he : (∫ c in r..hi, W a b c) = ∫ c in r..hi, (1/(a*b^2))*(1/c) := by
    apply intervalIntegral.integral_congr
    intro c hc
    rw [uIcc_of_le geometry.2.2.2.1.le] at hc
    rw [show W a b c=1/(a*b^2*c) from Omega3ElementaryRegularity.extension_eq
      (geometry.1.trans ha) (geometry.1.trans hb) ((geometry.1.trans geometry.2.2.1.le).trans hc.1)]
    ring
  rw [he,intervalIntegral.integral_const_mul,
    integral_one_div_of_pos (geometry.2.1.trans geometry.2.2.1)
      (geometry.2.1.trans (geometry.2.2.1.trans geometry.2.2.2.1))]
  ring

theorem blockMiddle_exact {a : ℝ} (ha : a∈Icc lo r) :
    blockMiddle a=log (hi/r)/a*(1/a-1/r) := by
  unfold blockMiddle
  have he : (∫ b in a..r, blockInner a b) = ∫ b in a..r, (log (hi/r)/a)*(1/b^2) := by
    apply intervalIntegral.integral_congr
    intro b hb
    rw [uIcc_of_le ha.2] at hb
    rw [blockInner_exact ha.1 (ha.1.trans hb.1)]
    ring
  rw [he,intervalIntegral.integral_const_mul,invsq_integral (geometry.2.1.trans_le ha.1) ha.2]

theorem block_mass_exact : (∫ a in lo..r, blockMiddle a)=
    log (hi/r)*(1/lo-(1+log (r/lo))/r) := by
  have hrec : IntervalIntegrable (fun a : ℝ => 1/a) volume lo r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le geometry.2.2.1.le]
    exact continuousOn_const.div continuousOn_id (fun a ha => (geometry.2.1.trans_le ha.1).ne')
  have he : (∫ a in lo..r, blockMiddle a)=
      log (hi/r)*((∫ a in lo..r, 1/a^2)-(1/r)*(∫ a in lo..r, 1/a)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (invsq_integrable geometry.2.1 geometry.2.2.1.le)
      (hrec.const_mul (1/r)),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le geometry.2.2.1.le] at ha
    rw [blockMiddle_exact ha]
    ring
  rw [he,invsq_integral geometry.2.1 geometry.2.2.1.le,
    integral_one_div_of_pos geometry.2.1 (geometry.2.1.trans geometry.2.2.1)]
  ring

def massLower : ℝ := Wu04FactorEnvelopes.lower (hi/r)*
  (1/lo-(1+Wu04FactorEnvelopes.upper (r/lo))/r)

def gain : ℝ := d*massLower

theorem mass_paid : massLower≤∫ a in lo..r, blockMiddle a := by
  rw [block_mass_exact]
  have hl := Wu04FactorEnvelopes.lower_le_log (by norm_num [hi,r,row1] : 1≤hi/r)
  have hu := Wu04FactorEnvelopes.log_le_upper (by norm_num [lo,hi,r,row1] : 1≤r/lo)
  have hl0 : 0≤Wu04FactorEnvelopes.lower (hi/r) := by
    norm_num [hi,r,row1,Wu04FactorEnvelopes.lower,Wu04FactorEnvelopes.leftFactor,
      Wu04FactorEnvelopes.rightFactor,lowerLog]
  have hm0 : 0≤1/lo-(1+Wu04FactorEnvelopes.upper (r/lo))/r := by
    norm_num [lo,hi,r,row1,Wu04FactorEnvelopes.upper,Wu04FactorEnvelopes.leftFactor,
      Wu04FactorEnvelopes.rightFactor,V,lowerLog,upperLog]
  have hm : 1/lo-(1+Wu04FactorEnvelopes.upper (r/lo))/r≤1/lo-(1+log (r/lo))/r := by
    have h := div_le_div_of_nonneg_right (add_le_add_right hu 1)
      (geometry.2.1.trans geometry.2.2.1).le
    linarith only [h]
  exact mul_le_mul hl hm hm0 (hl0.trans hl)

theorem inner_identity (phi a b : ℝ) : inner phi a b =
    Wu04MainTail.cap*(∫ c in b..hi, W a b c)-
      ∫ c in b..hi, omega3XIntegralKernelExtension phi a b c := by
  have hw : Continuous (fun c => W a b c) := by
    simpa only [Function.comp_def, Prod.fst, Prod.snd] using
      (Continuous.comp (g := fun p : ℝ × ℝ × ℝ => W p.1 p.2.1 p.2.2)
        (f := fun c : ℝ => (a,b,c)) W_cont
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have hk : Continuous (fun c => omega3XIntegralKernelExtension phi a b c) :=
    omega3XIntegralKernelExtension_continuous.comp (f := fun c : ℝ => (phi,a,b,c)) (by fun_prop)
  exact (intervalIntegral.integral_sub ((hw.const_mul _).intervalIntegrable _ _)
    (hk.intervalIntegrable _ _)).trans (by rw [intervalIntegral.integral_const_mul])

theorem middle_identity (phi a : ℝ) : middle phi a =
    Wu04MainTail.cap*(∫ b in a..hi, ∫ c in b..hi, W a b c)-
      ∫ b in a..hi, ∫ c in b..hi, omega3XIntegralKernelExtension phi a b c := by
  have hw : Continuous (fun b => ∫ c in b..hi, W a b c) :=
    by
      simpa only [Function.comp_def, Prod.fst, Prod.snd] using
        (Continuous.comp (g := fun p : ℝ × ℝ => ∫ c in p.2..hi, W p.1 p.2 c)
          (f := fun b : ℝ => (a,b)) (Omega3ElementaryRegularity.inner_continuous hi)
          (continuous_const.prodMk continuous_id))
  have hk : Continuous (fun b => ∫ c in b..hi, omega3XIntegralKernelExtension phi a b c) :=
    omega3XIntegral_innerExtension_continuous.comp (f := fun b : ℝ => (phi,hi,a,b)) (by fun_prop)
  unfold middle
  simp_rw [inner_identity]
  rw [intervalIntegral.integral_sub ((hw.const_mul _).intervalIntegrable _ _) (hk.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]

theorem deficit_identity (phi : ℝ) : (∫ a in lo..hi, middle phi a)=
    Wu04MainTail.cap*Elementary.elementaryMomentOne 1 lo hi-
      omega3XIntegral row1.kappa3 row1.kappa1 phi := by
  have hw : Continuous (fun a => ∫ b in a..hi, ∫ c in b..hi, W a b c) :=
    Omega3ElementaryRegularity.middle_continuous hi
  have hk : Continuous (fun a => ∫ b in a..hi, ∫ c in b..hi, omega3XIntegralKernelExtension phi a b c) :=
    omega3XIntegral_middleExtension_continuous.comp (f := fun a : ℝ => (phi,hi,a)) (by fun_prop)
  simp_rw [middle_identity]
  rw [intervalIntegral.integral_sub ((hw.const_mul _).intervalIntegrable _ _) (hk.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  have he : (∫ a in lo..hi, ∫ b in a..hi, ∫ c in b..hi, W a b c)=
      Elementary.elementaryMomentOne 1 lo hi := by
    calc
      _ = ∫ a in lo..hi, ∫ b in a..hi, ∫ c in b..hi, (1:ℝ)/(a*b^2*c) := by
        apply intervalIntegral.integral_congr
        intro a ha
        rw [uIcc_of_le (geometry.2.2.1.trans geometry.2.2.2.1).le] at ha
        exact Omega3ElementaryRegularity.middle_eq (geometry.1.trans ha.1) ha.2
      _ = _ := Omega3ElementaryMass.nested_eq_elementary geometry.2.1
        (geometry.2.2.1.trans geometry.2.2.2.1).le
  rw [he]
  have heK := omega3XIntegralExtension_eq (φ:=phi) geometry.1
    (geometry.2.2.1.trans geometry.2.2.2.1).le
  change _ - omega3XIntegralExtension lo hi phi = _
  rw [heK]
  rfl

theorem first_omega {phi : ℝ} (hp : 2≤phi) :
    omega3XIntegral row1.kappa3 row1.kappa1 phi≤Wu04MainProducer.omegaCap-gain := by
  have h := deficit_paid hp
  rw [deficit_identity] at h
  have hm := mul_le_mul_of_nonneg_left mass_paid d_pos.le
  change omega3XIntegral row1.kappa3 row1.kappa1 phi≤
    Wu04MainTail.cap*Elementary.elementaryMomentOne 1 lo hi-gain
  unfold gain
  linarith only [h,hm]

end

end Wu04RecoverGammaMass

end

section

-- Source: Wu04RecoverComplete

namespace Wu04RecoverComplete

open Wu2008DoubleSieve SecondFunctionalParameters SecondFunctionalJointTail

open ActualNineFeedback NodeExtension Wu08OriginalPsiRecovery

noncomputable section

def costCap : ℝ := Wu04RecoverCost.costCap-Wu04RecoverGammaMass.gain

theorem complete_cost_paid : coupledCostMass row1≤costCap := by
  have hc : coupledCostMass row1≤(Wu04MainProducer.omegaCap-Wu04RecoverGammaMass.gain)+Wu04RecoverCost.jointCap := by
    apply original_cost_of_pointwise
    · intro phi hphi
      exact Wu04RecoverGammaMass.first_omega hphi
    · intro phi hphi
      exact Wu04RecoverCost.kernel_paid hphi
  have he := Wu04MainProducer.complete_cap_identity
  have hb := Wu04WholeCostPaid.complete_cap_paid
  unfold costCap Wu04RecoverCost.costCap Wu04RecoverCost.jointCap
    Wu04ThreeCost.costCap Wu04ThreeCost.jointCap at *
  linarith only [hc,he,hb]

theorem actual {δ : ℝ} (hd : 0<δ) (hh : δ≤1/10) :
    (239555:ℝ)/5000000-2*costCap/(5*(1-2*δ))+
      coupledFeedback row1 (actualNine δ)≤wuImprovementLimit true δ row1.s := by
  have h := original_logs_actual_lower (coupledRow_geometry 0) hd hh
  change classicalNumerator row1/5-2*coupledCostMass row1/(5*(1-2*δ))+
    coupledFeedback row1 (actualNine δ)≤wuImprovementLimit true δ row1.s at h
  have hc := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left complete_cost_paid (by norm_num : (0:ℝ)≤2))
    (show 0≤5*(1-2*δ) by linarith)
  have hb := Wu04WholeReversePaid.first_classical
  linarith only [h,hc,hb]

end

end Wu04RecoverComplete

end

section

-- Source: Wu04CurveGeometry

namespace Wu04CurveGeometry

open Wu2008DoubleSieve Set MeasureTheory Real

open SecondFunctionalParameters SecondFunctionalPositive SecondFunctionalJointTail SecondFunctionalFourSevenths

open Wu04RecoverRectangle

noncomputable section

def rc : ℝ := (2-b-c)/4

def T : Set (Fin 3 → ℝ) := {t | a≤t 0 ∧ t 0≤b ∧ r<t 1 ∧ t 1≤rc ∧
  c≤t 2 ∧ t 2≤2-b-4*t 1}

theorem geometry : 0<a ∧ a≤b ∧ b<r ∧ r<rc ∧ rc<c ∧ c<f := by
  norm_num [a,b,c,f,r,rc,row1]

theorem T_measurable : MeasurableSet T := by
  unfold T
  have htop : Measurable (fun t : Fin 3 → ℝ => 2 - b - 4 * t 1) :=
    measurable_const.sub (measurable_const.mul (measurable_pi_apply 1))
  have ha : MeasurableSet {t : Fin 3 → ℝ | a ≤ t 0} :=
    measurableSet_le measurable_const (measurable_pi_apply 0)
  have hb : MeasurableSet {t : Fin 3 → ℝ | t 0 ≤ b} :=
    measurableSet_le (measurable_pi_apply 0) measurable_const
  have hr : MeasurableSet {t : Fin 3 → ℝ | r < t 1} :=
    measurableSet_lt measurable_const (measurable_pi_apply 1)
  have hrc : MeasurableSet {t : Fin 3 → ℝ | t 1 ≤ rc} :=
    measurableSet_le (measurable_pi_apply 1) measurable_const
  have hc : MeasurableSet {t : Fin 3 → ℝ | c ≤ t 2} :=
    measurableSet_le measurable_const (measurable_pi_apply 2)
  exact ha.inter (hb.inter (hr.inter (hrc.inter (hc.inter
    (measurableSet_le (measurable_pi_apply 2) htop)))))

theorem T_subset : T ⊆ LowerTripleContinuous.D (1/row1.S) (1/row1.kappa1)
    (1/row1.kappa2) (1/row1.kappa3) (1/row1.s) 3 := by
  intro t ht
  obtain ⟨h0,h0',h1,h1',h2,h2'⟩ := ht
  change a≤t 0 ∧ t 0≤b ∧ b≤t 1 ∧ t 1≤c ∧ c≤t 2 ∧ t 2≤f ∧ t 0≤t 1 ∧ t 1≤t 2
  have hb : b≤t 1 := (geometry.2.2.1.trans h1).le
  have hc : t 1≤c := h1'.trans geometry.2.2.2.2.1.le
  have hf : t 2≤f := by unfold r at h1; linarith
  exact ⟨h0,h0',hb,hc,h2,hf,h0'.trans hb,hc.trans h2⟩

theorem T_cube : T ⊆ continuousCube 3 :=
  T_subset.trans (LowerTripleContinuous.D_subset_cube (original_compact 0) 3)

theorem T_argument {phi : ℝ} (hphi : 2≤phi) {t : Fin 3 → ℝ} (ht : t∈T) :
    3≤(phi-(t 0+t 1+t 2))/t 1 := by
  have hp : 0<t 1 := by linarith [(T_cube ht 1 (mem_univ 1)).1]
  apply (le_div_iff₀ hp).2
  obtain ⟨_,hx,_,_,_,hz⟩ := ht
  linarith

theorem R_T_disjoint : Disjoint Wu04RecoverRectangle.R T := by
  apply Set.disjoint_left.mpr
  intro t hr ht
  exact (not_lt_of_ge (R_literal.mp hr).2.2.2.1) ht.2.2.1

theorem weight_literal (t : Fin 3 → ℝ) :
    geometricWeight 1 t = 1/(t 0*(t 1)^2*t 2) := by
  simp [geometricWeight,continuousDensity,Fin.prod_univ_succ]
  ring

theorem weight_lower {t : Fin 3 → ℝ} (ht : t∈T) :
    1/(b*rc^2*f) ≤ geometricWeight 1 t := by
  have hc := T_cube ht
  have h0 : 0<t 0 := by linarith [(hc 0 (mem_univ 0)).1]
  have h1 : 0<t 1 := by linarith [(hc 1 (mem_univ 1)).1]
  have h2 : 0<t 2 := by linarith [(hc 2 (mem_univ 2)).1]
  have ht' := T_subset ht
  have hz : t 2≤f := ht'.2.2.2.2.2.1
  rw [weight_literal]
  apply one_div_le_one_div_of_le (mul_pos (mul_pos h0 (sq_pos_of_pos h1)) h2)
  have hs : (t 1)^2 ≤ rc^2 := (sq_le_sq₀ h1.le (by norm_num [rc,b,c,row1])).mpr ht.2.2.2.1
  exact mul_le_mul (mul_le_mul ht.2.1 hs (sq_nonneg _) (by norm_num [b,row1]))
    hz h2.le (mul_nonneg (by norm_num [b,row1]) (sq_nonneg rc))

end

end Wu04CurveGeometry

end

section

-- Source: CoupledJFlat

namespace CoupledIntegralRecovery

open Real Set MeasureTheory NodeExtension ActualNineFeedback Wu2008DoubleSieve

open scoped Interval

noncomputable section

def jStart (s S : ℝ) : ℝ := S-S/s

end

end CoupledIntegralRecovery

end

section

-- Source: Wu08G6HighSplit

namespace Wu08G6High

open Set MeasureTheory QuarterTrim DirectFiniteF6 Wu08G6TableGeometryRecovery

open scoped Classical

noncomputable section

def highDomain : Set (ℝ × ℝ) := publishedReducedDomain ∩ {v | 1/4 < v.2}

theorem published_measurable : MeasurableSet publishedReducedDomain := by
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
    ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)))

theorem high_measurable : MeasurableSet highDomain :=
  published_measurable.inter (measurableSet_lt measurable_const measurable_snd)

theorem published_denominator {x y : ℝ} (h : (x,y) ∈ publishedReducedDomain) :
    0 < x*y*(1/2-x-y) ∧ 2*alpha^2*beta ≤ x*y*(1/2-x-y) := by
  obtain ⟨ha, _, hc, he⟩ := h
  have hx : 0 < x := alpha_pos.trans_le ha
  have hy : 0 < y := StaircaseShrink.fixed_bounds.1.trans_le hc
  have hz : 2*alpha ≤ 1/2-x-y := by linarith
  have hxy := mul_le_mul ha hc StaircaseShrink.fixed_bounds.1.le hx.le
  have hm := mul_le_mul hxy hz (by have := alpha_pos; positivity : 0 ≤ 2*alpha)
    (mul_nonneg hx.le hy.le)
  exact ⟨mul_pos (mul_pos hx hy) (by linarith [alpha_pos]), by nlinarith only [hm]⟩

theorem high_iff (x y : ℝ) : (x,y) ∈ highDomain ↔
    x ∈ Icc alpha (1/4-2*alpha) ∧ y ∈ Ioc (1/4) (1/2-2*alpha-x) := by
  have hab : 1/4-2*alpha ≤ beta := by norm_num [alpha,beta]
  have hb : beta ≤ (1:ℝ)/4 := by norm_num [beta]
  simp only [highDomain, publishedReducedDomain, mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨ha,_,_,hd⟩,hy⟩
    exact ⟨⟨ha,by linarith⟩,hy,by linarith⟩
  · rintro ⟨⟨ha,hx⟩,hy,hd⟩
    exact ⟨⟨ha,hx.trans hab,hb.trans hy.le,by linarith⟩,hy⟩

theorem high_x_bounds : alpha ≤ 1/4-2*alpha := by norm_num [alpha]

end

end Wu08G6High

end
