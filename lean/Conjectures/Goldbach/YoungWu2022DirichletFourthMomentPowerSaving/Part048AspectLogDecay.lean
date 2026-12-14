import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part044ShortBandPartition
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part040RealAngularCut
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part045UniformAspectSlice
import Mathlib.Data.ZMod.ValMinAbs
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part046HeckeRegularProfileWindow
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part025OppositeIntervalTransform
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part023HeckeParameterProfile
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part010PowerWindow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part003SwitchedDivisorRectangle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part030RadialMellinPair
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part043HeckeCongruenceSlice

-- AspectLogDecay
section
open Complex Real MeasureTheory Set Filter
namespace YoungWu
open private kernel slice_kernel from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part044ShortBandPartition
open private chord_domain from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part030RadialMellinPair

theorem hurwitz_log_aspect_decay :
    ∃B:ℝ,0≤B ∧ ∀(d s t:Bool) (u:ℝ),
      ‖hurwitzSignedAspectDensity d s t (Real.exp u)‖≤B*Real.exp (-|u|/4):=by
  obtain ⟨C,c0,H⟩:=hurwitz_ratio_physical_bounds
  let f:=fun y:ℝ=>|hurwitzTotientDiscrepancy y| *y^(-(3/2):ℝ)
  let ν:=volume.restrict (Ioi (0:ℝ))
  have raw:=(hurwitz_totient_discrepancy_mellin (z:=1/2) (by norm_num) (by norm_num)).1.norm
  have fi:Integrable f ν:=by
    apply IntegrableOn.congr_fun raw _ measurableSet_Ioi
    intro y (yp:0<y);dsimp only [f];rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_cpow_eq_rpow_re_of_pos yp];norm_num
  let Z:=∫y,f y ∂ν
  have zp:0≤Z:=integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono (fun y (yp:0<y)=>mul_nonneg (abs_nonneg _) (rpow_nonneg yp.le _)))
  let G:=fun d=>∫a in hurwitzUnitChordDomain d,hurwitzChordEnvelope d a
  let D:=C*Z*(|G true|+|G false|)
  have d0:0≤D:=mul_nonneg (mul_nonneg c0 zp) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have bound (d s t:Bool) {R:ℝ} (rp:0<R):‖hurwitzAspectDensity d s t R‖≤D*(R*hurwitzRatioDecay R):=by
    let decay:=hurwitzRatioDecay R
    have rd:0≤decay:=by dsimp [decay,hurwitzRatioDecay];split <;> exact rpow_nonneg rp.le _
    have point (a:ℝ) (ha:a∈hurwitzUnitChordDomain d):
        ‖∫y,kernel d s t y a R ∂ν‖≤(C*Z*decay)*hurwitzChordEnvelope d a:=by
      let w:=C*decay*hurwitzChordEnvelope d a
      have bd:∀ᵐ y ∂ν,‖kernel d s t y a R‖≤w*f y:=by
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y (yp:0<y)
        dsimp only [kernel];rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (H d s t yp ha rp).2 (abs_nonneg _)).trans_eq (by dsimp only [w,f,decay];ring)
      have q:=norm_integral_le_of_norm_le (fi.const_mul w) bd
      rw [MeasureTheory.integral_const_mul] at q
      exact q.trans_eq (by dsimp only [w,Z];ring)
    have q:=norm_integral_le_of_norm_le ((hurwitz_chord_envelope_integrable d).const_mul (C*Z*decay))
      ((ae_restrict_mem (μ:=volume) (chord_domain d)).mono point)
    rw [MeasureTheory.integral_const_mul] at q
    have eq:=congrArg norm (slice_kernel d s t rp)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),norm_neg] at eq
    have g: G d ≤ |G true|+|G false|:=by cases d <;> linarith [le_abs_self (G false),le_abs_self (G true),abs_nonneg (G true),abs_nonneg (G false)]
    have z:=mul_le_mul_of_nonneg_left (eq.le.trans q) rp.le
    rw [←mul_assoc,mul_inv_cancel₀ rp.ne',one_mul] at z
    apply z.trans
    calc
       _ ≤ R*(C*Z*decay*(|G true|+|G false|)):=by gcongr
       _ = _:=by dsimp only [D,decay];ring
  have direct (d s t:Bool) (x:ℝ):‖hurwitzAspectDensity d s t (Real.exp x)‖≤D*Real.exp (-|x|/4):=by
    apply (bound d s t (Real.exp_pos x)).trans_eq
    congr 1
    dsimp only [hurwitzRatioDecay]
    by_cases hx:x≤0
    · rw [ite_eq_left (Real.exp_le_one_iff.mpr hx),abs_of_nonpos hx,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,←Real.exp_add]
      congr 1;ring
    · rw [ite_eq_right (fun h=>hx (Real.exp_le_one_iff.mp h)),abs_of_pos (lt_of_not_ge hx),Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,←Real.exp_add]
      congr 1;ring
  refine ⟨2*D,by positivity,?_⟩
  intro d s t u
  cases d
  · simp only [hurwitzSignedAspectDensity,Bool.false_eq_true,ite_false,←Real.exp_neg]
    apply (norm_add_le ..).trans
    apply (add_le_add (direct true s t u) (direct true t s (-u))).trans_eq
    rw [abs_neg];ring
  · exact (direct false s t u).trans (by nlinarith only [mul_nonneg d0 (Real.exp_pos (-|u|/4)).le])

end YoungWu
end

-- ForwardRealBoundary
section
open Real MeasureTheory Set Filter
namespace YoungWu
open private forward_Haar from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part044ShortBandPartition

noncomputable def hurwitzForwardLogKernel (s t:Bool) (r:ℝ):ℂ:=hurwitzSignedAspectDensity (s.xor t) s t (Real.exp r)

noncomputable def hurwitzForwardRealBoundary (s t:Bool):ℂ:=
  -((6/π^2:ℝ):ℂ)*(∫r:ℝ,|r| • hurwitzForwardLogKernel s t r)

theorem hurwitz_forward_log_kernel (s t:Bool):
    Integrable (hurwitzForwardLogKernel s t) ∧
    (∫r:ℝ,hurwitzForwardLogKernel s t r)=hurwitzForwardContinuum s t:=by
  let f:=hurwitzSignedAspectDensity (s.xor t) s t
  obtain ⟨fi,I⟩:=forward_Haar s t
  have eq:(fun u:ℝ=>Real.exp u • ((Real.exp u)⁻¹ • f (Real.exp u)))=hurwitzForwardLogKernel s t:=by
    funext u;rw [smul_smul,mul_inv_cancel₀ (Real.exp_pos u).ne',one_smul];rfl
  have h:=(integrable_comp_exp (fun R:ℝ=>R⁻¹ • f R)).mpr fi
  have q:=integral_comp_exp (fun R:ℝ=>R⁻¹ • f R)
  exact ⟨eq ▸ h,(congrArg (fun z:ℝ→ℂ=>∫r:ℝ,z r) eq).symm.trans (q.trans I)⟩

theorem hurwitz_forward_real_second_order :
    ∃C:ℝ,0≤C ∧ ∀s t:Bool,
    Integrable (fun x:ℝ=>Real.exp (|x|/8)*‖hurwitzForwardLogKernel s t x‖) ∧
    ∀{T:ℝ},0≤T→
    ‖((6/π^2:ℝ):ℂ)*(∫x in (0:ℝ)..T,∫y in (0:ℝ)..T,hurwitzForwardLogKernel s t (y-x))-
      ((2*T:ℝ):ℂ)*hurwitzTrueForwardSlope s t-hurwitzForwardRealBoundary s t‖≤C*Real.exp (-T/8):=by
  obtain ⟨B,b0,F⟩:=hurwitz_log_aspect_decay
  let v:=fun x:ℝ=>Real.exp (-|x|/8)
  have vi:Integrable v:=by
    have lo:IntegrableOn v (Iic 0):=by
      apply (integrableOn_exp_mul_Iic (a:=1/8) (by norm_num) 0).congr_fun _ measurableSet_Iic
      intro x (hx:x≤0);dsimp only [v];rw [abs_of_nonpos hx];congr 1;ring
    have hi:IntegrableOn v (Ioi 0):=by
      apply (integrableOn_exp_mul_Ioi (a:=-(1/8)) (by norm_num) 0).congr_fun _ measurableSet_Ioi
      intro x (hx:0<x);dsimp only [v];rw [abs_of_pos hx];congr 1;ring
    simpa only [Iic_union_Ioi,integrableOn_univ] using lo.union hi
  let Z:=6/π^2
  have zp:0<Z:=by dsimp only [Z];positivity
  let A:=∫u:ℝ,v u
  have a0:0≤A:=integral_nonneg (fun x=>(Real.exp_pos _).le)
  refine ⟨Z*(8*(B*A)),by positivity,?_⟩
  intro s t
  let f:=hurwitzForwardLogKernel s t
  obtain ⟨fi,fe⟩:=hurwitz_forward_log_kernel s t
  let w:=fun x:ℝ=>Real.exp (|x|/8)*‖f x‖
  have m:AEStronglyMeasurable w:=((Real.continuous_exp.comp (continuous_abs.div_const _)).aestronglyMeasurable).mul fi.norm.aestronglyMeasurable
  have dom (x:ℝ):w x≤B*v x:=by
    apply (mul_le_mul_of_nonneg_left (F (s.xor t) s t x) (Real.exp_pos _).le).trans_eq
    dsimp only [v];rw [mul_left_comm,←Real.exp_add];congr 2;ring
  have wi:Integrable w:=(vi.const_mul B).mono' m (.of_forall (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤w x from mul_nonneg (Real.exp_pos _).le (norm_nonneg _))];exact dom x))
  refine ⟨wi,?_⟩
  intro T t0
  have bound:=(hurwitz_real_angular_second_order t0 fi wi)
  let I:=∫x in (0:ℝ)..T,∫y in (0:ℝ)..T,f (y-x)
  let J:=∫r:ℝ,|r| • f r
  have eq:(Z:ℂ)*I-((2*T:ℝ):ℂ)*hurwitzTrueForwardSlope s t-hurwitzForwardRealBoundary s t=
      (Z:ℂ)*(I-(T • (∫r:ℝ,f r)-J)):=by
    rw [hurwitz_computed_forward_slope];simp only [f,fe,hurwitzForwardRealBoundary,J,Complex.real_smul]
    dsimp only [Z];push_cast;ring
  have wb:(∫x:ℝ,w x)≤B*A:=by simpa only [MeasureTheory.integral_const_mul,A] using integral_mono wi (vi.const_mul B) dom
  change ‖(Z:ℂ)*I-((2*T:ℝ):ℂ)*hurwitzTrueForwardSlope s t-hurwitzForwardRealBoundary s t‖≤_
  rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos zp]
  apply (mul_le_mul_of_nonneg_left bound zp.le).trans
  calc
    _ ≤ Z*((8*(B*A))*Real.exp (-T/8)):=by gcongr
    _ = _:=by ring

end YoungWu
end

-- AspectGainSharp
section
open Real MeasureTheory Set Filter
namespace YoungWu

noncomputable def hurwitzAspectLogBox (a b c d:ℝ) (w z:Bool):ℂ:=
  ((6/π^2:ℝ):ℂ)*(∫x in a..b,∫y in c..d,hurwitzForwardLogKernel w z (y-x))

theorem hurwitz_aspect_gain_log_square :
    ∃C:ℝ,0≤C ∧ ∀s t:Bool,∀{T:ℝ},0≤T→
    ‖hurwitzAspectLogBox 0 T 0 T s t-((2*T:ℝ):ℂ)*hurwitzTrueForwardSlope s t-
      hurwitzForwardRealBoundary s t‖≤C*Real.exp (-T/4):=by
  obtain ⟨B,b0,F⟩:=hurwitz_log_aspect_decay
  let v:=fun x:ℝ=>Real.exp (-|x|/8)
  have vi:Integrable v:=by
    have lo:IntegrableOn v (Iic 0):=by
      apply (integrableOn_exp_mul_Iic (a:=1/8) (by norm_num) 0).congr_fun _ measurableSet_Iic
      intro x (hx:x≤0);dsimp only [v];rw [abs_of_nonpos hx];congr 1;ring
    have hi:IntegrableOn v (Ioi 0):=by
      apply (integrableOn_exp_mul_Ioi (a:=-(1/8)) (by norm_num) 0).congr_fun _ measurableSet_Ioi
      intro x (hx:0<x);dsimp only [v];rw [abs_of_pos hx];congr 1;ring
    simpa only [Iic_union_Ioi,integrableOn_univ] using lo.union hi
  let Z:=6/π^2
  have zp:0<Z:=by dsimp only [Z];positivity
  let A:=∫u:ℝ,v u
  have a0:0≤A:=integral_nonneg (fun x=>(Real.exp_pos _).le)
  refine ⟨Z*(8*B*(A+A)),by positivity,?_⟩
  intro s t T t0
  let f:=hurwitzForwardLogKernel s t
  obtain ⟨fi,fe⟩:=hurwitz_forward_log_kernel s t
  obtain ⟨_,_,M⟩:=hurwitz_forward_real_second_order
  have em:Integrable (fun x:ℝ=>Real.exp (|x|/8)*‖f x‖):=(M s t).1
  let I:=∫x in (0:ℝ)..T,∫y in (0:ℝ)..T,f (y-x)
  let J:=∫r:ℝ,|r| • f r
  have eq:(Z:ℂ)*I-((2*T:ℝ):ℂ)*hurwitzTrueForwardSlope s t-hurwitzForwardRealBoundary s t=
      (Z:ℂ)*(I-(T • (∫r:ℝ,f r)-J)):=by
    rw [hurwitz_computed_forward_slope];simp only [f,fe,hurwitzForwardRealBoundary,J,Complex.real_smul]
    dsimp only [Z];push_cast;ring
  change ‖(Z:ℂ)*I-((2*T:ℝ):ℂ)*hurwitzTrueForwardSlope s t-hurwitzForwardRealBoundary s t‖≤_
  rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos zp,mul_assoc Z]
  apply mul_le_mul_of_nonneg_left _ zp.le
  dsimp only [I,J]
  have moment:Integrable (fun r:ℝ=>|r| • f r):=by
    apply (em.const_mul 8).mono' (continuous_abs.aestronglyMeasurable.smul fi.aestronglyMeasurable)
    filter_upwards with r
    change ‖|r| • f r‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_abs]
    have h:=Real.add_one_le_exp (|r|/8)
    nlinarith only [mul_le_mul_of_nonneg_right h (norm_nonneg (f r)),norm_nonneg (f r)]
  let w:=fun r:ℝ=>max 0 (T-|r|)
  have wi:Integrable (fun r:ℝ=>w r • f r):=by
    apply (fi.norm.const_mul T).mono' ((measurable_const.max (measurable_const.sub measurable_id.abs)).aestronglyMeasurable.smul fi.aestronglyMeasurable)
    filter_upwards with r
    change ‖max 0 (T-|r|) • f r‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (le_max_left ..)]
    exact mul_le_mul_of_nonneg_right (max_le t0 (by linarith [abs_nonneg r])) (norm_nonneg _)
  have ti:Integrable (fun r:ℝ=>T • f r):=fi.smul T
  have di:Integrable (fun r:ℝ=>T • f r-|r| • f r):=ti.sub moment
  rw [hurwitz_real_angular_overlap t0 fi,←integral_smul,←integral_sub ti moment,←integral_sub wi di]
  let D:=8*B*Real.exp (-T/4)
  have d0:0≤D:=by dsimp only [D];positivity
  have mi:Integrable (fun r:ℝ=>v (r-T)):=vi.comp_sub_right T
  have pi:Integrable (fun r:ℝ=>v (r+T)):=vi.comp_add_right T
  have err:∀ᵐ r:ℝ,‖w r • f r-(T • f r-|r| • f r)‖≤D*(v (r-T)+v (r+T)):=by
    filter_upwards with r
    rw [←sub_smul,←sub_smul,norm_smul,Real.norm_eq_abs]
    by_cases h:|r|≤T
    · dsimp only [w];rw [max_eq_right (sub_nonneg.mpr h),sub_self,abs_zero,zero_mul]
      dsimp only [v];positivity
    have rt:=le_of_not_ge h
    dsimp only [w];rw [max_eq_left (sub_nonpos.mpr rt),zero_sub,neg_sub,abs_of_nonneg (sub_nonneg.mpr rt)]
    have dif:|r|-T≤8*Real.exp ((|r|-T)/8):=by linarith only [Real.add_one_le_exp ((|r|-T)/8)]
    have dom:‖f r‖≤B*Real.exp (-|r|/4):=F (s.xor t) s t r
    apply (mul_le_mul dif dom (norm_nonneg _) (by positivity)).trans
    calc
      _ = D*v (|r|-T):=by
        dsimp only [D,v];rw [abs_of_nonneg (sub_nonneg.mpr rt)]
        rw [mul_mul_mul_comm 8 _ B,←Real.exp_add,mul_assoc (8*B),←Real.exp_add]
        congr 2;ring
      _ ≤ _:=by
        apply mul_le_mul_of_nonneg_left _ d0
        rcases le_total 0 r with rp|rn
        · rw [abs_of_nonneg rp];exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [abs_of_nonpos rn,show -r-T= -(r+T) by ring]
          dsimp only [v];rw [abs_neg];exact le_add_of_nonneg_left (Real.exp_pos _).le
  have vi2:Integrable (fun r:ℝ=>v (r-T)+v (r+T)):=mi.add pi
  apply (norm_integral_le_of_norm_le (vi2.const_mul D) err).trans_eq
  rw [MeasureTheory.integral_const_mul,integral_add mi pi,integral_sub_right_eq_self,integral_add_right_eq_self]
  dsimp only [D,A];ring

end YoungWu
end

-- HeckeCompletedTail
section
open Finset Complex
namespace YoungWu

private theorem triv {q:ℕ} [NeZero q] (r s:ZMod q) : ‖estKloosterman r s‖ ≤ q := by
  unfold estKloosterman
  apply (norm_sum_le ..).trans
  have un (t:ZMod q) : ‖ZMod.stdAddChar t‖=1 := Circle.norm_coe _
  simp only [un,sum_const,card_univ,nsmul_eq_mul,mul_one,ZMod.card_units_eq_totient]
  exact_mod_cast Nat.totient_le q

private theorem signed_range {q:ℕ} [NeZero q] (r:ZMod q) :
    2*|(r.valMinAbs:ℝ)|≤(q:ℝ) := by
  have h : 2*r.valMinAbs.natAbs ≤ q := by have t:=ZMod.natAbs_valMinAbs_le r;omega
  have abs : (r.valMinAbs.natAbs:ℝ)=|(r.valMinAbs:ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun x:ℤ=>(x:ℝ)) (Int.natCast_natAbs r.valMinAbs)
  rw [←abs];exact_mod_cast h

theorem hurwitz_hecke_completed_tail (j:ℕ) :
    ∃D:ℝ,0≤D ∧ ∀ (p:ℕ),0<p → ∀ (Q:Finset ℕ),
      (∀i∈Q,i<3*p) → ∀ {α β η T:ℝ},
      0<α→0<β→0<η→η≤1/136→α*β≤η→1≤α*p→1≤β*p→0<T→
      ∀ S : (i:ℕ)→Finset (ZMod (i+1) × ZMod (i+1)),
      (∀ i∈Q,∀ z∈S i, T≤α*|(z.1.valMinAbs:ℝ)| ∨ T≤β*|(z.2.valMinAbs:ℝ)|) →
      ‖∑ i∈Q,∑ z∈S i,hurwitzPhysicalDFT p (i+1) α β η z.1 z.2 *
        estKloosterman z.1 (-(p:ZMod (i+1))^2*z.2)‖/((p:ℝ)+1)^2 ≤ D*(p:ℝ)^2/(η*T^j) := by
  obtain ⟨A,ap,xx⟩:=hurwitz_hecke_true_fourier_tail j false
  obtain ⟨B,bp,yy⟩:=hurwitz_hecke_true_fourier_tail j true
  let C:=max A B
  have cp : 0≤C:=ap.trans (le_max_left ..)
  refine ⟨81*C,by positivity,?_⟩
  intro p pp Q cap α β η T aa bb ep sm ab aw bw tp S outside
  have pr:(0:ℝ)<p:=by exact_mod_cast pp
  have cost (i:ℕ) (hi:i∈Q) (z:ZMod (i+1)×ZMod (i+1)) (hz:z∈S i) :
      ‖hurwitzPhysicalDFT p (i+1) α β η z.1 z.2‖≤C/(η*T^j) := by
    have weight : T^j*‖hurwitzPhysicalDFT p (i+1) α β η z.1 z.2‖≤C/η := by
      rcases outside i hi z hz with h|h
      · have ex:=xx p (i+1) pp aa bb ep sm ab aw bw tp.le z.1 z.2 z.1.valMinAbs
          (by simp) (signed_range z.1) h
        exact ex.trans (div_le_div_of_nonneg_right (le_max_left ..) ep.le)
      · have ex:=yy p (i+1) pp aa bb ep sm ab aw bw tp.le z.1 z.2 z.2.valMinAbs
          (by simp) (signed_range z.2) h
        exact ex.trans (div_le_div_of_nonneg_right (le_max_right ..) ep.le)
    apply (le_div_iff₀ (mul_pos ep (pow_pos tp j))).mpr
    have W:=(le_div_iff₀ ep).mp weight
    linarith only [show ‖hurwitzPhysicalDFT p (i+1) α β η z.1 z.2‖*(η*T^j)=
      T^j*‖hurwitzPhysicalDFT p (i+1) α β η z.1 z.2‖*η by ring,W]
  let V:=C/(η*T^j)
  have vp:0≤V:=by dsimp only [V];positivity
  have per (i:ℕ) (hi:i∈Q) : ‖∑ z∈S i,hurwitzPhysicalDFT p (i+1) α β η z.1 z.2 *
        estKloosterman z.1 (-(p:ZMod (i+1))^2*z.2)‖≤(3*(p:ℝ))^3*V := by
    have q0 : ((i+1:ℕ):ℝ)≤3*(p:ℝ) := by exact_mod_cast cap i hi
    have cc : ((S i).card:ℝ)≤((i+1:ℕ):ℝ)^2 := by
      have a:=(S i).card_le_univ
      simpa [Fintype.card_prod,ZMod.card,pow_two] using (show ((S i).card:ℝ)≤(Fintype.card (ZMod (i+1)×ZMod (i+1)):ℝ) by exact_mod_cast a)
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _z∈S i,V*(3*p) := by
        apply sum_le_sum;intro z hz;rw [norm_mul]
        exact mul_le_mul (cost i hi z hz) ((triv ..).trans q0) (norm_nonneg _) vp
      _ = ((S i).card:ℝ)*(V*(3*p)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (3*(p:ℝ))^2*(V*(3*p)) := by
        apply mul_le_mul_of_nonneg_right (cc.trans (sq_le_sq₀ (by positivity) (by positivity) |>.mpr q0)) (by positivity)
      _ = _ := by ring
  have cq : (Q.card:ℝ)≤3*(p:ℝ) := by
    have sub : Q⊆range (3*p) := fun i hi=>mem_range.mpr (cap i hi)
    exact_mod_cast (card_le_card sub).trans_eq (card_range _)
  apply (div_le_iff₀ (by positivity)).mpr
  apply (norm_sum_le ..).trans
  apply (sum_le_sum per).trans
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ (3*(p:ℝ))*((3*p)^3*V) := mul_le_mul_of_nonneg_right cq (by positivity)
    _ = 81*C*(p:ℝ)^2/(η*T^j)*(p:ℝ)^2 := by dsimp only [V];ring
    _ ≤ _ := by gcongr;linarith

end YoungWu
end

-- HeckePowerTail
section
open Finset Real
namespace YoungWu

theorem hurwitz_hecke_power_tail :
    ∃D:ℝ,0≤D ∧ ∀ (p:ℕ),0<p → ∀(Q:Finset ℕ),
      (∀i∈Q,i<3*p) → ∀{α β η T:ℝ},
      0<α→0<β→η≤1/136→α*β≤η→1≤α*p→1≤β*p→
      (p:ℝ)^(-(1/2000:ℝ))≤η→(p:ℝ)^(1/2000:ℝ)≤T→
      ∀ S : (i:ℕ)→Finset (ZMod (i+1)×ZMod (i+1)),
      (∀i∈Q,∀ z∈S i, T≤α*|(z.1.valMinAbs:ℝ)| ∨ T≤β*|(z.2.valMinAbs:ℝ)|) →
      ‖∑i∈Q,∑z∈S i,hurwitzPhysicalDFT p (i+1) α β η z.1 z.2 *
        estKloosterman z.1 (-(p:ZMod (i+1))^2*z.2)‖/((p:ℝ)+1)^2 ≤
        D*(p:ℝ)^(-(999/2000:ℝ)) := by
  obtain ⟨D,d0,tail⟩:=hurwitz_hecke_completed_tail 5000
  refine ⟨D,d0,?_⟩
  intro p pp Q cap α β η T ap bp sm ab aw bw el tl S cut
  have pr:(0:ℝ)<p:=by exact_mod_cast pp
  have ep:0<η:=(Real.rpow_pos_of_pos pr _).trans_le el
  have tp:0<T:=(Real.rpow_pos_of_pos pr _).trans_le tl
  apply (tail p pp Q cap ap bp ep sm ab aw bw tp S cut).trans
  have pow5000 : ((p:ℝ)^(1/2000:ℝ))^5000≤T^5000 := pow_le_pow_left₀ (by positivity) tl _
  have den : (p:ℝ)^(4999/2000:ℝ) ≤ η*T^5000 := by
    have t:=mul_le_mul el pow5000 (by positivity) ep.le
    refine (le_of_eq ?_).trans t
    rw [←Real.rpow_natCast ((p:ℝ)^(1/2000:ℝ)) 5000,←Real.rpow_mul pr.le,←Real.rpow_add pr]
    congr 1;norm_num
  calc
    _ ≤ D*(p:ℝ)^2/(p:ℝ)^(4999/2000:ℝ) := by gcongr
    _ = _ := by
      rw [mul_div_assoc,←Real.rpow_two,←Real.rpow_sub pr]
      congr 2;norm_num

end YoungWu
end

-- HeckeVariancePieces
section
open Finset Real Matrix MeasureTheory
open scoped Classical ENNReal YoungWu.HurwitzOrbit
namespace YoungWu

noncomputable def hurwitzHeckeFreqTerm (p i:ℕ) (α β η:ℝ) (r s:ZMod (i+1)):ℂ:=
  hurwitzPhysicalDFT p (i+1) α β η r s*estKloosterman r (-(p:ZMod (i+1))^2*s)

noncomputable def hurwitzHeckeOuterModes (q R S:ℕ) [NeZero q]:Finset (ZMod q×ZMod q):=
  univ.filter (fun z=>¬(z.1.valMinAbs.natAbs≤R ∧ z.2.valMinAbs.natAbs≤S))

theorem hurwitz_hecke_partition_modes (q R S:ℕ) [NeZero q] (f:ZMod q→ZMod q→ℂ):
    let U (M:ℕ):=univ.filter (fun z:ZMod q=>z≠0 ∧ z.valMinAbs.natAbs≤M)
    (∑r:ZMod q,∑s:ZMod q,f r s)=f 0 0+
      ((∑s∈U S,f 0 s)+(∑r∈U R,f r 0))+
      (∑r∈U R,∑s∈U S,f r s)+∑z∈hurwitzHeckeOuterModes q R S,f z.1 z.2:=by
  classical
  intro U
  let full:Finset (ZMod q×ZMod q):=univ
  let ins:=fun z:ZMod q×ZMod q=>z.1.valMinAbs.natAbs≤R ∧ z.2.valMinAbs.natAbs≤S
  have h (M:ℕ) (z:ZMod q):z∈insert 0 (U M) ↔ z.valMinAbs.natAbs≤M:=by
    by_cases e:z=0 <;> simp [U,e]
  have rect:full.filter ins=(insert 0 (U R))×ˢ(insert 0 (U S)):=by
    ext z;simp [full,ins,h]
  have t:=sum_filter_add_sum_filter_not full ins (fun z=>f z.1 z.2)
  change (∑z∈full.filter ins,f z.1 z.2)+(∑z∈hurwitzHeckeOuterModes q R S,f z.1 z.2)=_ at t
  rw [rect,sum_product] at t
  have nz (M:ℕ):(0:ZMod q)∉U M:=by simp [U]
  simp only [sum_insert (nz _),sum_add_distrib] at t
  change _=(f 0 0+_+_+_)
  have cv:(∑z∈full,f z.1 z.2)=∑r:ZMod q,∑s:ZMod q,f r s:=by
    change (∑z∈(univ:Finset (ZMod q))×ˢuniv,f z.1 z.2)=_
    rw [sum_product]
  rw [←cv,←t];ring

theorem hurwitz_hecke_slice_frequencies (p i:ℕ) (α β η:ℝ):
    hurwitzHeckeAllModuliSlice p (i+1) (hurwitzHeckeOffBox p α β)
      (hurwitzHeckeSliceWeight (fun g=>(hurwitzRealOverlap α β η g:ℂ)) p (i+1))=
      ∑r:ZMod (i+1),∑s:ZMod (i+1),hurwitzHeckeFreqTerm p i α β η r s:=by
  simp only [hurwitzHeckeAllModuliSlice,dite_eq_right (Nat.succ_ne_zero i),hurwitzHeckeFreqTerm,
    hurwitzPhysicalDFT,Finset.sum_div]
  apply sum_congr rfl;intro r _
  apply sum_congr rfl;intro s _
  ring

theorem hurwitz_hecke_actual_outer:
    ∃D:ℝ,0≤D ∧ ∀(p N R S:ℕ),0<p→N≤3*p→∀{α β η T:ℝ},
    0<α→0<β→η≤1/136→α*β≤η→1≤α*p→1≤β*p→
    (p:ℝ)^(-(1/2000:ℝ))≤η→(p:ℝ)^(1/2000:ℝ)≤T→⌊T/α⌋₊≤R→⌊T/β⌋₊≤S→
    ‖∑i∈range N,∑z∈hurwitzHeckeOuterModes (i+1) R S,
      hurwitzHeckeFreqTerm p i α β η z.1 z.2‖/((p:ℝ)+1)^2≤D*(p:ℝ)^(-(999/2000:ℝ)):=by
  obtain ⟨D,d0,tail⟩:=hurwitz_hecke_power_tail
  refine ⟨D,d0,?_⟩
  intro p N R S pp np α β η T ap bp eh ab pa pb el tl hr hs
  apply tail p pp (range N) (fun i hi=>(mem_range.mp hi).trans_le np) ap bp eh ab pa pb el tl
  intro i _ z hz
  have h:= (mem_filter.mp hz).2
  change ¬(_≤R ∧ _≤S) at h
  have lift (m:ℤ) (a:ℝ) (a0:0<a) (big:⌊T/a⌋₊ < m.natAbs):T≤a*|(m:ℝ)|:=by
    have b:= (Nat.lt_of_floor_lt big).le
    have e:(m.natAbs:ℝ)=|(m:ℝ)|:=by
      simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun t:ℤ=>(t:ℝ)) (Int.natCast_natAbs m)
    rw [e] at b
    simpa only [mul_comm] using (div_le_iff₀ a0).mp b
  by_cases x:z.1.valMinAbs.natAbs≤R
  · exact Or.inr (lift _ _ bp (lt_of_le_of_lt hs (lt_of_not_ge (fun y=>h ⟨x,y⟩))))
  · exact Or.inl (lift _ _ ap (hr.trans_lt (lt_of_not_ge x)))

end YoungWu
end

-- HeckeCentralModeWindow
section
open Real Finset
namespace YoungWu
open private dft_outside from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part045UniformAspectSlice

def hurwitzHeckeSignedLifts (M:ℕ) : Finset ℤ := (Icc (-(M:ℤ)) M).erase 0

noncomputable def hurwitzHeckeLowModes (q M:ℕ) [NeZero q] : Finset (ZMod q) :=
  univ.filter (fun z=>z≠0 ∧ z.valMinAbs.natAbs≤M)

private theorem lift_mem (n:ℤ) (M:ℕ) : n∈hurwitzHeckeSignedLifts M ↔ n≠0 ∧ n.natAbs≤M := by
  simp only [hurwitzHeckeSignedLifts,mem_erase,mem_Icc]
  omega

private theorem lift_char {M q:ℕ} [NeZero q] (small:2*M<q) {n:ℤ} (h:n.natAbs≤M) :
    (n:ZMod q).valMinAbs=n := by
  apply (ZMod.valMinAbs_spec _ _).mpr
  exact ⟨rfl,by change -((q:ℕ):ℤ)<n*2 ∧ n*2≤q;omega⟩

private theorem sum_lifts {M q:ℕ} [NeZero q] (small:2*M<q) (f:ZMod q→ℂ):
    ∑z∈hurwitzHeckeLowModes q M,f z=∑n∈hurwitzHeckeSignedLifts M,f (n:ZMod q) := by
  symm
  apply sum_nbij' (fun n:ℤ=>(n:ZMod q)) ZMod.valMinAbs
  · intro n hn;obtain ⟨nz,le⟩:=(lift_mem ..).mp hn
    have e:=lift_char small le
    simp only [hurwitzHeckeLowModes,mem_filter,mem_univ,true_and,e]
    exact ⟨fun eq=>nz (by simpa [eq] using e.symm),le⟩
  · intro z hz;obtain ⟨nz,le⟩:=(mem_filter.mp hz).2
    exact (lift_mem ..).mpr ⟨mt (ZMod.valMinAbs_eq_zero z).mp nz,le⟩
  · intro n hn;exact lift_char small ((lift_mem ..).mp hn).2
  · intro z _;exact ZMod.coe_valMinAbs _
  · simp

private theorem sum_signed (M:ℕ) (f:ℤ→ℂ) :
    ∑n∈hurwitzHeckeSignedLifts M,f n=(∑k∈Icc 1 M,f (k:ℤ))+∑k∈Icc 1 M,f (-(k:ℤ)) := by
  let P:=(Icc 1 M).image (fun k:ℕ=>(k:ℤ))
  let N:=(Icc 1 M).image (fun k:ℕ=>-(k:ℤ))
  have e:hurwitzHeckeSignedLifts M=P∪N:=by
    ext n;rw [lift_mem,mem_union];simp only [P,N,mem_image,mem_Icc]
    constructor
    · rintro ⟨nz,le⟩;by_cases pos:0<n
      · left;exact ⟨n.natAbs,⟨by omega,le⟩,by omega⟩
      · right;exact ⟨n.natAbs,⟨by omega,le⟩,by omega⟩
    · rintro (⟨k,h,rfl⟩|⟨k,h,rfl⟩) <;> omega
  have d:Disjoint P N:=by
    apply disjoint_left.mpr;intro n hn hm
    obtain ⟨k,hh,rfl⟩:=mem_image.mp hn;obtain ⟨l,ll,eq⟩:=mem_image.mp hm
    have := (mem_Icc.mp hh).1;have := (mem_Icc.mp ll).1;omega
  rw [e,sum_union d]
  dsimp only [P,N]
  congr 1
  · apply sum_image;intro a _ b _ e;exact Int.ofNat.inj e
  · apply sum_image;intro a _ b _ e;exact Int.ofNat.inj (neg_inj.mp e)

private theorem sum_neg_lifts (R:ℕ) (f:ℤ→ℂ) :
    ∑n∈hurwitzHeckeSignedLifts R,f n=∑n∈hurwitzHeckeSignedLifts R,f (-n) := by
  rw [sum_signed,sum_signed];simp only [neg_neg];exact add_comm ..

noncomputable def hurwitzHeckeRetainedPairs (R S:ℕ) := (Icc 1 S)×ˢhurwitzHeckeSignedLifts R

noncomputable def hurwitzHeckeSpectrumTerm (p i:ℕ) (α β η:ℝ) (τ:ℤ) (z:ℕ×ℤ) : ℂ :=
  hurwitzHeckeActualDFT p (i+1) α β η ((-τ*z.2:ℤ):ZMod (i+1)) ((τ*(z.1:ℤ):ℤ):ZMod (i+1))/
    ((i+1:ℕ):ℂ)^2 * integerEstKloosterman (i+1) (-τ*z.2) (-((p^2:ℕ):ℤ)*(τ*(z.1:ℤ)))

theorem hurwitz_hecke_central_mode_window {p N R S:ℕ} (pp:0<p) (rm:4*R<p) (sm:4*S<p)
    {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (eh:η≤1/136) (ab:α*β≤η) :
    (∑i∈range N,∑r∈hurwitzHeckeLowModes (i+1) R,∑s∈hurwitzHeckeLowModes (i+1) S,
      hurwitzPhysicalDFT p (i+1) α β η r s*estKloosterman r (-(p:ZMod (i+1))^2*s))=
    (∑z∈hurwitzHeckeRetainedPairs R S,∑i∈range N,hurwitzHeckeSpectrumTerm p i α β η 1 z)+
     ∑z∈hurwitzHeckeRetainedPairs R S,∑i∈range N,hurwitzHeckeSpectrumTerm p i α β η (-1) z := by
  let H (i:ℕ) (r s:ZMod (i+1)):=hurwitzPhysicalDFT p (i+1) α β η r s*estKloosterman r (-(p:ZMod (i+1))^2*s)
  have form (i:ℕ) (z:ℕ×ℤ) (τ:ℤ) : hurwitzHeckeSpectrumTerm p i α β η τ z =
      H i ((-τ*z.2:ℤ):ZMod (i+1)) ((τ*(z.1:ℤ):ℤ):ZMod (i+1)) := by
    simp [hurwitzHeckeSpectrumTerm,H,integerEstKloosterman,hurwitzPhysicalDFT,hurwitzHeckeActualDFT]
  change (∑i∈_,∑r∈_,∑s∈_,H i r s)=_
  rw [sum_comm (s:=hurwitzHeckeRetainedPairs R S),sum_comm (s:=hurwitzHeckeRetainedPairs R S),←sum_add_distrib]
  apply sum_congr rfl;intro i _
  simp only [form]
  by_cases near:p≤2*(i+1)
  · clear form
    clear_value H
    rw [sum_comm,sum_lifts (show 2*S < i+1 by omega),sum_signed]
    simp_rw [sum_lifts (show 2*R < i+1 by omega)]
    simp only [hurwitzHeckeRetainedPairs,sum_product,neg_one_mul,one_mul,neg_neg,Int.cast_neg,Int.cast_natCast]
    apply congrArg₂ (·+·) _ rfl
    apply sum_congr rfl;intro k _
    simpa only [Int.cast_neg] using sum_neg_lifts R (fun n=>H i (n:ZMod (i+1)) (k:ZMod (i+1)))
  · have pr:0<(p:ℝ):=by exact_mod_cast pp
    have half:((i+1:ℕ):ℝ)/(p:ℝ)<1/2:=(div_lt_iff₀ pr).mpr (by
      have h:(2:ℝ)*(i+1)<p:=by exact_mod_cast (show 2*(i+1)<p by omega)
      push_cast;linarith)
    have bad : 17 < |(((i+1:ℕ):ℝ)/(p:ℝ)-1)/η| := by
      rw [abs_div,abs_of_pos ep,lt_div_iff₀ ep];have a:=neg_le_abs ((((i+1:ℕ):ℝ)/(p:ℝ))-1)
      linarith only [a,half,eh]
    have van (r s:ZMod (i+1)):H i r s=0:=by simp [H,dft_outside pp ap bp ep eh ab bad r s]
    simp [van]

end YoungWu
end

-- HeckeVarianceAssembly
section
open Finset Real Matrix MeasureTheory
open scoped Classical ENNReal YoungWu.HurwitzOrbit
namespace YoungWu

noncomputable def hurwitzHeckeFrameVariance (p:ℕ) [Fact p.Prime] (α β η:ℝ):ℝ:=
  ∫x in hurwitzFrameDomain,((hurwitzHeckeQuotientAverage p
    (hurwitzSLPeriod (hurwitzPositiveBump α β η)) x).toReal-1)^2 ∂hurwitzProbabilityHaar

noncomputable def hurwitzHeckeCentralAxis (p N R S:ℕ) (α β η:ℝ):ℂ:=
  ∑i∈range N,((∑s∈hurwitzHeckeLowModes (i+1) S,hurwitzHeckeFreqTerm p i α β η 0 s)+
    (∑r∈hurwitzHeckeLowModes (i+1) R,hurwitzHeckeFreqTerm p i α β η r 0))

noncomputable def hurwitzHeckeCentralBulk (p N R S:ℕ) (α β η:ℝ):ℂ:=
  ∑i∈range N,∑r∈hurwitzHeckeLowModes (i+1) R,∑s∈hurwitzHeckeLowModes (i+1) S,
    hurwitzHeckeFreqTerm p i α β η r s

noncomputable def hurwitzHeckeOuterSum (p N R S:ℕ) (α β η:ℝ):ℂ:=
  ∑i∈range N,∑z∈hurwitzHeckeOuterModes (i+1) R S,hurwitzHeckeFreqTerm p i α β η z.1 z.2

noncomputable def hurwitzHeckeVertical (p:ℕ) (α β η:ℝ):ℂ:=
  ∑y∈(hurwitzHeckeOffInterval p β).erase 0,hurwitzHeckeSliceWeight
    (fun g=>(hurwitzRealOverlap α β η g:ℂ)) p p (0,y)

theorem hurwitz_hecke_variance_frequency_identity (p N R S:ℕ) [Fact p.Prime] (nn:2*p-1≤N)
    {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (ah:α≤1/8) (bh:β≤1/8) (eh:η≤1/32) (ab:α*β≤η):
    hurwitzHeckeFrameVariance p α β η =
      hurwitzRealOverlap α β η 1/((p:ℝ)+1) + (hurwitzActualZeroMode p N α β η-1).re +
      ((hurwitzHeckeCentralAxis p N R S α β η).re+(hurwitzHeckeCentralBulk p N R S α β η).re+
      (hurwitzHeckeOuterSum p N R S α β η).re+(hurwitzHeckeVertical p α β η).re)/((p:ℝ)+1)^2:=by
  have orig:=hurwitz_normalized_square p ap bp ep ah bh eh ab
  have diag:=hurwitz_overlap_integral_eq α β η 1 (hurwitz_real_bump_nonneg ap bp ep (by linarith) ab)
  simp only [one_mul,←sq] at diag
  rw [hurwitz_real_bump_square ap bp ep (by linarith) ab] at diag
  have comp:=hurwitz_hecke_unrestricted_profile_window p N nn ap bp ep ah bh eh ab
    (hurwitzHeckeOffBox p α β) (fun _ h=>h)
  dsimp only at orig comp
  simp_rw [hurwitz_hecke_slice_frequencies] at comp
  let f:=hurwitzHeckeFreqTerm p
  let z:ℂ:=∑i∈range N,f i α β η 0 0
  have row (i:ℕ):=hurwitz_hecke_partition_modes (i+1) R S (f i α β η)
  change ∀i,(∑r,∑s,f i α β η r s)=_ at row
  change (∑_i∈_,_)=(∑i∈range N,∑r,∑s,f i α β η r s)+hurwitzHeckeVertical p α β η at comp
  simp_rw [row] at comp
  simp only [sum_add_distrib] at comp
  change _=z+((∑i∈range N,∑s∈hurwitzHeckeLowModes (i+1) S,f i α β η 0 s)+
    (∑i∈range N,∑r∈hurwitzHeckeLowModes (i+1) R,f i α β η r 0))+
    hurwitzHeckeCentralBulk p N R S α β η+hurwitzHeckeOuterSum p N R S α β η+hurwitzHeckeVertical p α β η at comp
  have axis:((∑i∈range N,∑s∈hurwitzHeckeLowModes (i+1) S,f i α β η 0 s)+
    (∑i∈range N,∑r∈hurwitzHeckeLowModes (i+1) R,f i α β η r 0))=hurwitzHeckeCentralAxis p N R S α β η:=by
    rw [hurwitzHeckeCentralAxis,sum_add_distrib]
  rw [axis] at comp
  have realEq:=congrArg Complex.re comp
  simp only [Complex.re_sum,Complex.ofReal_re,Complex.add_re] at realEq
  have zer:(hurwitzActualZeroMode p N α β η-1).re=z.re/((p:ℝ)+1)^2-1:=by
    change (z/((p:ℂ)+1)^2-1).re=_
    rw [show ((p:ℂ)+1)^2=((((p:ℝ)+1)^2:ℝ):ℂ) by push_cast;rfl]
    simp only [Complex.sub_re,Complex.one_re,div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  unfold hurwitzHeckeFrameVariance
  rw [orig,←diag,realEq,zer];ring

theorem hurwitz_hecke_variance_main_modes:
    ∃C:ℝ,0≤C ∧ ∀(p N R S:ℕ) [Fact p.Prime],2*p-1≤N→N≤3*p→∀{α β η T:ℝ},
    0<α→0<β→α≤1/8→β≤1/8→η≤1/136→α*β≤η→1≤α*p→1≤β*p→
    (p:ℝ)^(-(1/2000:ℝ))≤η→(p:ℝ)^(1/2000:ℝ)≤T→⌊T/α⌋₊≤R→⌊T/β⌋₊≤S→
    hurwitzHeckeFrameVariance p α β η≤‖hurwitzActualZeroMode p N α β η-1‖+
    ‖hurwitzHeckeCentralAxis p N R S α β η‖/((p:ℝ)+1)^2+
    ‖hurwitzHeckeCentralBulk p N R S α β η‖/((p:ℝ)+1)^2+
    C*(1/(p*α*β*η)+1/(p*α*η)+(p:ℝ)^(-(999/2000:ℝ))) := by
  obtain ⟨D,d0,tail⟩:=hurwitz_hecke_actual_outer
  obtain ⟨V,v0,vert⟩:=hurwitz_hecke_true_singular_axis
  obtain ⟨K,k0,cap⟩:=hurwitz_overlap_height
  refine ⟨K+V+D,by positivity,?_⟩
  intro p N R S _ np pn α β η T ap bp ah bh eh ab pa pb el tl hr hs
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have ep:0<η:=(Real.rpow_pos_of_pos pp _).trans_le el
  have h:=hurwitz_hecke_variance_frequency_identity p N R S np ap bp ep ah bh (by linarith) ab
  have t:=tail p N R S (Fact.out:p.Prime).pos pn ap bp eh ab pa pb el tl hr hs
  change ‖hurwitzHeckeOuterSum p N R S α β η‖/_≤_ at t
  have v:=vert p ap bp ep (by linarith) ab
  change ‖hurwitzHeckeVertical p α β η‖/_≤_ at v
  have d:hurwitzRealOverlap α β η 1/((p:ℝ)+1)≤K*(1/(p*α*β*η)):=by
    have kk:hurwitzRealOverlap α β η 1≤K/(α*β*η):=
      (Complex.re_le_norm (hurwitzRealOverlap α β η 1:ℂ)).trans (cap ap bp ep (by linarith) ab 1)
    calc
      _≤(K/(α*β*η))/((p:ℝ)+1):=by gcongr
      _≤(K/(α*β*η))/(p:ℝ):=by gcongr;linarith
      _=_:=by ring
  rw [h,add_div,add_div,add_div]
  have le (x:ℂ):x.re/((p:ℝ)+1)^2≤‖x‖/((p:ℝ)+1)^2:=by gcongr;exact Complex.re_le_norm _
  have v':V/(p*α*η)=V*(1/(p*α*η)):=by ring
  rw [v'] at v
  have u:0≤1/((p:ℝ)*α*β*η):=by positivity
  have w:0≤1/((p:ℝ)*α*η):=by positivity
  have pov:0≤(p:ℝ)^(-(999/2000:ℝ)):=by positivity
  have sum:K*(1/(p*α*β*η))+V*(1/(p*α*η))+D*(p:ℝ)^(-(999/2000:ℝ))≤
      (K+V+D)*(1/(p*α*β*η)+1/(p*α*η)+(p:ℝ)^(-(999/2000:ℝ))):=by
    nlinarith only [mul_nonneg k0 w,mul_nonneg k0 pov,mul_nonneg v0 u,mul_nonneg v0 pov,mul_nonneg d0 u,mul_nonneg d0 w]
  linarith only [sum,d,Complex.re_le_norm (hurwitzActualZeroMode p N α β η-1),
    le (hurwitzHeckeCentralAxis p N R S α β η),le (hurwitzHeckeCentralBulk p N R S α β η),
    (le (hurwitzHeckeOuterSum p N R S α β η)).trans t,(le (hurwitzHeckeVertical p α β η)).trans v]

end YoungWu
end

-- HeckeCentralBudget
section
open Real
namespace YoungWu
open private polylog_loss from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices

private theorem log_levels {p:ℕ} (pp:0<p) :
    ((Nat.log 2 p+1:ℕ):ℝ)≤(1+1/log 2)*(1+log (p:ℝ)):=by
  have p1 : (1:ℝ)≤p := by exact_mod_cast pp
  have l2 : 0<log 2 := log_pos (by norm_num)
  have a : (2:ℝ)^(Nat.log 2 p)≤(p:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 pp.ne'
  have l:=log_le_log (by positivity) a
  rw [log_pow] at l
  have n := (le_div_iff₀ l2).mpr l
  push_cast
  rw [show (1+1/log 2)*(1+log (p:ℝ))=1+1/log 2+log p+log p/log 2 by ring]
  linarith only [n,log_nonneg p1,div_nonneg (by norm_num : (0:ℝ)≤1) l2.le]

theorem hurwitz_hecke_central_budget :
    ∃C:ℝ,0≤C ∧ ∀ (p:ℕ),0<p →
    let η:=(p:ℝ)^(-(1/2000):ℝ)
    let X:=(p:ℝ)^(381/1000:ℝ)
    (((Nat.log 2 p + 1:ℕ):ℝ)^2 * ((p:ℝ)^4)^(1/2000:ℝ) * (p:ℝ)^(1/2000:ℝ) *
        η⁻¹^9 * X * p * Real.sqrt p * (1+Real.log p)) ≤
      C*(p:ℝ)^(-(1/10):ℝ)*((p:ℝ)+1)^2 := by
  obtain ⟨D,dp,h⟩:=polylog_loss 3 (by norm_num : 0<(1/200:ℝ))
  let c:=1+1/log 2
  have cp:0<c:=by dsimp only [c];have:=log_pos (by norm_num : (1:ℝ)<2);positivity
  refine ⟨c^2*D,by positivity,?_⟩
  intro p pn η X
  have pp:0<(p:ℝ):=by exact_mod_cast pn
  have po:1≤(p:ℝ):=by exact_mod_cast pn
  have lp:0≤1+log (p:ℝ):=by linarith [log_nonneg po]
  have levels:((Nat.log 2 p+1:ℕ):ℝ)^2*(1+log (p:ℝ))≤c^2*D*(p:ℝ)^(1/200:ℝ):=by
    calc
      _ ≤ (c*(1+log (p:ℝ)))^2*(1+log (p:ℝ)):=by gcongr;exact log_levels pn
      _ = c^2*(1+log (p:ℝ))^3:=by ring
      _ ≤ c^2*(D*(p:ℝ)^(1/200:ℝ)):=mul_le_mul_of_nonneg_left (h po) (sq_nonneg _)
      _ = _:=by ring
  let W:=((p:ℝ)^4)^(1/2000:ℝ)*(p:ℝ)^(1/2000:ℝ)*η⁻¹^9*X*p*Real.sqrt p
  have wp:0≤W:=by dsimp only [W,η,X];positivity
  have exp:(p:ℝ)^(1/200:ℝ)*W ≤ (p:ℝ)^(-(1/10):ℝ)*((p:ℝ)+1)^2:=by
    have inv:η⁻¹=(p:ℝ)^(1/2000:ℝ):=by dsimp only [η];rw [rpow_neg pp.le,inv_inv]
    have left:(p:ℝ)^(1/200:ℝ)*W=(p:ℝ)^(1893/1000:ℝ):=by
      dsimp only [W,X]
      rw [inv,←rpow_mul_natCast pp.le,←rpow_natCast_mul pp.le,sqrt_eq_rpow]
      conv_lhs => arg 2;arg 1;arg 2;rw [←rpow_one (p:ℝ)]
      simp only [←rpow_add pp];norm_num
    rw [left]
    calc
      _ ≤ (p:ℝ)^(-(1/10:ℝ)+2):=rpow_le_rpow_of_exponent_le po (by norm_num)
      _ = (p:ℝ)^(-(1/10):ℝ)*(p:ℝ)^2:=by rw [rpow_add pp,rpow_two]
      _ ≤ _:=by gcongr;linarith
  calc
    _ = (((Nat.log 2 p+1:ℕ):ℝ)^2*(1+log (p:ℝ)))*W:=by dsimp only [W];ring
    _ ≤ (c^2*D*(p:ℝ)^(1/200:ℝ))*W:=mul_le_mul_of_nonneg_right levels wp
    _ = c^2*D*((p:ℝ)^(1/200:ℝ)*W):=by ring
    _ ≤ c^2*D*((p:ℝ)^(-(1/10):ℝ)*((p:ℝ)+1)^2):=mul_le_mul_of_nonneg_left exp (by positivity)
    _ = _:=by ring

end YoungWu
end

-- HeckeProductDyadic
section
open Real Finset
namespace YoungWu
open private rawScale raw_scale from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass
open private interval_mem from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part043HeckeCongruenceSlice
open private side_card from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part045UniformAspectSlice

private theorem phase_cost {p:ℕ} (pp:0<(p:ℝ)) {α β η:ℝ} (ep:0<η)
    {v:ℤ×ℤ} (hv:v∈hurwitzHeckeOffBox p α β) {z:ℕ×ℤ} {τ:ℤ} (sg:τ=1 ∨ τ= -1)
    (x:η*α*(z.2.natAbs:ℝ)≤1) (y:η*β*(z.1:ℝ)≤1) :
    |η*hurwitzHeckePhysicalPhase p τ v z|≤8 := by
  have xb:=(interval_mem ..).mp (mem_product.mp hv).1
  have yb:=(interval_mem ..).mp (mem_product.mp hv).2
  have t:|(τ:ℝ)|=1:=by rcases sg with rfl|rfl <;> norm_num
  have e:(z.2.natAbs:ℝ)=|(z.2:ℝ)|:=by
    simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun x:ℤ=>(x:ℝ)) (Int.natCast_natAbs z.2)
  rw [e] at x
  unfold hurwitzHeckePhysicalPhase
  push_cast
  rw [abs_mul,abs_of_pos ep,abs_div,abs_neg,abs_of_pos pp,←mul_div_assoc,div_le_iff₀ pp]
  have bb:=abs_add_le ((v.1:ℝ)*(-(τ:ℝ)*(z.2:ℝ))) ((v.2:ℝ)*((τ:ℝ)*(z.1:ℝ)))
  simp only [abs_mul,abs_neg,t,one_mul,abs_of_nonneg (show (0:ℝ)≤(z.1:ℝ) by positivity)] at bb
  calc
    _ ≤ η*(|((v.1:ℤ):ℝ)| *|(z.2:ℝ)|+|((v.2:ℤ):ℝ)| *(z.1:ℝ)) := mul_le_mul_of_nonneg_left bb ep.le
    _ ≤ η*((4*α*p)*|(z.2:ℝ)|+(4*β*p)*(z.1:ℝ)) := by gcongr
    _ = 4*(η*α*|(z.2:ℝ)|)*p+4*(η*β*(z.1:ℝ))*p := by ring
    _ ≤ 8*(p:ℝ) := by nlinarith only [mul_le_mul_of_nonneg_right x pp.le,mul_le_mul_of_nonneg_right y pp.le]

theorem hurwitz_hecke_product_dyadic {ε:ℝ} (ee:0<ε):
    ∃D:ℝ,0≤D ∧ ∀ (p:ℕ) [Fact p.Prime] {α β η X:ℝ},0<α→0<β→0<η→η≤1/136→α*β≤η→
    1≤α*p→1≤β*p→0≤X→X^2≤p→ ∀(S:Finset (ℕ×ℤ)) {τ:ℤ}, (τ=1∨τ= -1)→
    (∀z∈S,0<z.1 ∧ 0<z.2.natAbs ∧ z.1<p ∧ z.2.natAbs≤p ∧ (z.1:ℝ)*(z.2.natAbs:ℝ)≤X^2 ∧
      η*α*(z.2.natAbs:ℝ)≤1 ∧ η*β*(z.1:ℝ)≤1) →
    ‖∑z∈S,∑i∈range ⌈(5/2:ℝ)*(p:ℝ)⌉₊,hurwitzHeckeSpectrumTerm p i α β η τ z‖ ≤
      D*((Nat.log 2 p + 1:ℕ):ℝ)^2 * ((p:ℝ)^4)^ε * (p:ℝ)^ε *
        η⁻¹^9 * X * p * Real.sqrt p * (1+Real.log p) := by
  obtain ⟨B,b0,bd⟩:=hurwitz_hecke_true_central_spectrum ee 8
  let C:ℝ:=(Real.pi^2/6)*81*B*((4:ℝ)^ε)*((8:ℝ)^ε)
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro p _ α β η X ap bp ep eh ab aw bw xp xcap S τ sg hz
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have lp:0≤1+Real.log (p:ℝ):=by linarith only [Real.log_nonneg p1]
  have card:((hurwitzHeckeOffBox p α β).card:ℝ)≤81*α*β*p^2:=by
    simp only [hurwitzHeckeOffBox,card_product,Nat.cast_mul]
    exact (mul_le_mul (side_card p aw) (side_card p bw) (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  let index (z:ℕ×ℤ):= (Nat.log 2 z.1,Nat.log 2 z.2.natAbs)
  let I:=S.image index
  let V (z:ℕ×ℤ):=∑i∈range ⌈(5/2:ℝ)*(p:ℝ)⌉₊,hurwitzHeckeSpectrumTerm p i α β η τ z
  let G:=C*((p:ℝ)^4)^ε*(p:ℝ)^ε*η⁻¹^9*X*p*Real.sqrt p*(1+Real.log p)
  have gp:0≤G:=by dsimp only [G,C];positivity
  have ci:((I.card:ℕ):ℝ)≤((Nat.log 2 p + 1:ℕ):ℝ)^2:=by
    have sub:I⊆range (Nat.log 2 p+1)×ˢrange (Nat.log 2 p+1):=by
      intro i hi;obtain ⟨z,zs,rfl⟩:=mem_image.mp hi
      have t:=hz z zs;exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) t.2.2.1.le)),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) t.2.2.2.1))⟩
    exact_mod_cast (card_le_card sub).trans_eq (by simp [sq]:_= (Nat.log 2 p+1)^2)
  have per (i:ℕ×ℕ) (hi:i∈I):‖∑z∈S.filter (fun z=>index z=i),V z‖≤G:=by
    let F:=rawScale i.1
    let J:=rawScale i.2
    have non (j:ℕ):0≤rawScale j:=by
      change 0≤(2:ℝ)^j-1/2
      linarith only [one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=j)]
    have f0:0≤F:=non i.1;have j0:0≤J:=non i.2
    have box (z:ℕ×ℤ) (zs:z∈S.filter (fun z=>index z=i)) :
        (z.1:ℝ)∈Set.Ioc F (2*F) ∧ (z.2.natAbs:ℝ)∈Set.Ioc J (2*J):=by
      obtain ⟨ss,eq⟩:=mem_filter.mp zs
      subst i
      exact ⟨raw_scale _ (hz _ ss).1,raw_scale _ (hz _ ss).2.1⟩
    obtain ⟨w,ws,wi⟩:=mem_image.mp hi
    have wbox:=box w (mem_filter.mpr ⟨ws,wi⟩)
    have wdata:=hz w ws
    have fj:F*J≤X^2:=(mul_le_mul wbox.1.1.le wbox.2.1.le j0 (Nat.cast_nonneg w.1)).trans wdata.2.2.2.2.1
    have cap:=fj.trans xcap
    have b:=bd p F J α β η _ τ f0 j0 cap ap bp ep eh ab sg
      (fun z h=>(hz z (mem_filter.mp h).1).2.2.1) box
      (fun v hv z h=>phase_cost pp ep hv sg (hz z (mem_filter.mp h).1).2.2.2.2.2.1 (hz z (mem_filter.mp h).1).2.2.2.2.2.2)
    apply b.trans
    have A:(p:ℝ)^2*(4*F*J)*p≤4*(p:ℝ)^4:=by
      calc
        _ = 4*(F*J)*((p:ℝ)^3) := by ring
        _ ≤ 4*(p:ℝ)*(p:ℝ)^3 := by gcongr
        _ = _ := by ring
    have D:8*F*J≤8*(p:ℝ):=by linarith only [mul_le_mul_of_nonneg_left cap (show (0:ℝ)≤8 by norm_num)]
    have AA:=Real.rpow_le_rpow (show 0≤(p:ℝ)^2*(4*F*J)*p by positivity) A ee.le
    have DD:=Real.rpow_le_rpow (show 0≤8*F*J by positivity) D ee.le
    have sqr:= (Real.sqrt_le_sqrt fj).trans_eq (Real.sqrt_sq xp)
    rw [Real.mul_rpow (show (0:ℝ)≤4 by norm_num) (show 0≤(p:ℝ)^4 by positivity)] at AA
    rw [Real.mul_rpow (show (0:ℝ)≤8 by norm_num) pp.le] at DD
    have normfac:((Real.pi^2/6)/(α*β*η))*((hurwitzHeckeOffBox p α β).card:ℝ)/(p:ℝ)^2≤(Real.pi^2/6)*81/η:=by
      apply (div_le_iff₀ (sq_pos_of_pos pp)).mpr
      apply (mul_le_mul_of_nonneg_left card (by positivity)).trans_eq
      field_simp
    calc
      _ ≤ ((Real.pi^2/6)*81/η)*
         (B*((4:ℝ)^ε*((p:ℝ)^4)^ε)*((8:ℝ)^ε*(p:ℝ)^ε)*(η*η⁻¹^9)*X*p*Real.sqrt p*(1+Real.log p)) := by
          gcongr
      _ = G := by dsimp only [G,C];field_simp
  change ‖∑z∈S,V z‖ ≤ _
  rw [←sum_fiberwise_of_maps_to (t:=I) (fun z h=>mem_image_of_mem index h) V]
  apply (norm_sum_le ..).trans ((sum_le_sum per).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right ci gp).trans_eq (by dsimp only [G];ring)

end YoungWu
end

-- HeckeCentralDyadic
section
open Real Finset
namespace YoungWu

theorem hurwitz_hecke_central_dyadic {ε:ℝ} (ee:0<ε):
    ∃D:ℝ,0≤D ∧ ∀ (p:ℕ) [Fact p.Prime] {α β η X:ℝ},0<α→0<β→0<η→η≤1/136→α*β≤η→
    1≤α*p→1≤β*p→0≤X→X^2≤p→ ∀(S:Finset (ℕ×ℤ)) {τ:ℤ}, (τ=1∨τ= -1)→
    (∀z∈S,0<z.1 ∧ 0<z.2.natAbs ∧ z.1<p ∧ z.2.natAbs≤p ∧ (z.1:ℝ)≤X ∧ (z.2.natAbs:ℝ)≤X ∧
      η*α*(z.2.natAbs:ℝ)≤1 ∧ η*β*(z.1:ℝ)≤1) →
    ‖∑z∈S,∑i∈range ⌈(5/2:ℝ)*(p:ℝ)⌉₊,hurwitzHeckeSpectrumTerm p i α β η τ z‖ ≤
      D*((Nat.log 2 p + 1:ℕ):ℝ)^2 * ((p:ℝ)^4)^ε * (p:ℝ)^ε *
        η⁻¹^9 * X * p * Real.sqrt p * (1+Real.log p) := by
  obtain ⟨D,d0,bound⟩:=hurwitz_hecke_product_dyadic ee
  refine ⟨D,d0,?_⟩
  intro p _ α β η X ap bp ep eh ab aw bw xp xcap S τ sg hz
  apply bound p ap bp ep eh ab aw bw xp xcap S sg
  intro z zs
  obtain ⟨a,b,c,d,f,j,u,v⟩:=hz z zs
  exact ⟨a,b,c,d,(mul_le_mul f j (Nat.cast_nonneg _) xp).trans_eq (sq X).symm,u,v⟩

end YoungWu
end

-- HeckeTrueCentralSaving
section
open Real Finset
namespace YoungWu


theorem hurwitz_hecke_true_central_saving :
    ∃C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] {K U:ℝ},
    (p:ℝ)^(31/100:ℝ)≤K → (p:ℝ)^(31/100:ℝ)≤U →
    let η:=(p:ℝ)^(-(1/2000):ℝ)
    let α:=η*K^2/p
    let β:=η*U^2/p
    let R:=⌊1/(η*α)⌋₊
    let S:=⌊1/(η*β)⌋₊
    η≤1/136 → α*β≤η →
    ‖∑i∈range ⌈(5/2:ℝ)*(p:ℝ)⌉₊,
      ∑r∈hurwitzHeckeLowModes (i+1) R,∑s∈hurwitzHeckeLowModes (i+1) S,
        hurwitzPhysicalDFT p (i+1) α β η r s*estKloosterman r (-(p:ZMod (i+1))^2*s)‖/((p:ℝ)+1)^2 ≤
      C*(p:ℝ)^(-(1/10):ℝ) := by
  obtain ⟨B,b0,bd⟩:=hurwitz_hecke_central_dyadic (by norm_num : 0<(1/2000:ℝ))
  obtain ⟨D,d0,cost⟩:=hurwitz_hecke_central_budget
  refine ⟨2*B*D,by positivity,?_⟩
  intro p _ K U k u η α β R S sm ab
  have pn:0<p:=(Fact.out:p.Prime).pos
  have pp:0<(p:ℝ):=by exact_mod_cast pn
  have ep:0<η:=Real.rpow_pos_of_pos pp _
  let X:=(p:ℝ)^(381/1000:ℝ)
  have xp:0≤X:=Real.rpow_nonneg pp.le _
  obtain ⟨ap,bp,aw,bw,rX,sX,rm,sm',xx,rx,sy⟩:=hurwitz_hecke_central_scale k u sm
  let Z:=hurwitzHeckeRetainedPairs R S
  let total (τ:ℤ):=∑z∈Z,∑i∈range ⌈(5/2:ℝ)*(p:ℝ)⌉₊,hurwitzHeckeSpectrumTerm p i α β η τ z
  have mem (z:ℕ×ℤ) (zs:z∈Z):0<z.1 ∧ 0<z.2.natAbs ∧ z.1<p ∧ z.2.natAbs≤p ∧
      (z.1:ℝ)≤X ∧ (z.2.natAbs:ℝ)≤X ∧ η*α*(z.2.natAbs:ℝ)≤1 ∧ η*β*(z.1:ℝ)≤1:=by
    obtain ⟨zz,zz'⟩:=mem_product.mp zs
    obtain ⟨zpos,cap⟩:=mem_Icc.mp zz
    obtain ⟨nz,rcap⟩:=(lift_mem ..).mp zz'
    have sr:(z.1:ℝ)≤S:=by exact_mod_cast cap
    have rr:(z.2.natAbs:ℝ)≤R:=by exact_mod_cast rcap
    change 4*R<p at rm;change 4*S<p at sm'
    exact ⟨zpos,by omega,by omega,by omega,sr.trans sX,rr.trans rX,
      (mul_le_mul_of_nonneg_left rr (mul_pos ep ap).le).trans rx,(mul_le_mul_of_nonneg_left sr (mul_pos ep bp).le).trans sy⟩
  have each (τ:ℤ) (sign:τ=1∨τ= -1):‖total τ‖≤B*D*(p:ℝ)^(-(1/10):ℝ)*((p:ℝ)+1)^2:=by
    apply (bd p ap bp ep sm ab aw bw xp xx Z sign mem).trans
    calc
      _ = B*(((Nat.log 2 p+1:ℕ):ℝ)^2*((p:ℝ)^4)^(1/2000:ℝ)*(p:ℝ)^(1/2000:ℝ)*
        η⁻¹^9*X*p*Real.sqrt p*(1+Real.log p)):=by ring
      _ ≤ B*(D*(p:ℝ)^(-(1/10):ℝ)*((p:ℝ)+1)^2):=mul_le_mul_of_nonneg_left (cost p pn) b0
      _ = _:=by ring
  apply (div_le_iff₀ (by positivity : 0<((p:ℝ)+1)^2)).mpr
  rw [hurwitz_hecke_central_mode_window pn rm sm' ap bp ep sm ab]
  change ‖total 1+total (-1)‖≤_
  apply (norm_add_le ..).trans
  linarith only [each 1 (Or.inl rfl),each (-1) (Or.inr rfl)]

end YoungWu
end

-- HeckeVariancePower
section
open Real Finset
namespace YoungWu

theorem hurwitz_hecke_bandwidth_lower {p K:ℝ} (pp:0<p) (k:p^(31/100:ℝ)≤K):
    p^(-(761/2000):ℝ)≤p^(-(1/2000):ℝ)*K^2/p:=by
  have base:0≤p^(31/100:ℝ):=Real.rpow_nonneg pp.le _
  calc
    _ = p^(-(1/2000):ℝ)*(p^(31/100:ℝ))^2/p:=by
      rw [←Real.rpow_mul_natCast pp.le,←Real.rpow_add pp]
      conv_rhs => rhs;rw [←Real.rpow_one p]
      rw [←Real.rpow_sub pp];congr 1;norm_num
    _ ≤ _:=by gcongr

theorem hurwitz_hecke_diagonal_power {p α β η:ℝ} (pp:1≤p)
    (a:p^(-(761/2000):ℝ)≤α) (b:p^(-(761/2000):ℝ)≤β) (e:p^(-(1/2000):ℝ)≤η):
    1/(p*α*β*η)+1/(p*α*η)+p^(-(999/2000):ℝ)≤3*p^(-(1/5):ℝ):=by
  have pr:0<p:=by linarith
  have lo:0<p^(-(761/2000):ℝ):=Real.rpow_pos_of_pos pr _
  have leη:0<p^(-(1/2000):ℝ):=Real.rpow_pos_of_pos pr _
  have aa:0<α:=lo.trans_le a
  have bb:0<β:=lo.trans_le b
  have ee:0<η:=leη.trans_le e
  have id:(1:ℝ)/p^(1/5:ℝ)=p^(-(1/5):ℝ):=by rw [Real.rpow_neg pr.le,one_div]
  have x:1/(p*α*β*η)≤p^(-(1/5):ℝ):=by
    rw [←id];apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos pr _)
    calc
      _ ≤ p^(1+(-(761/2000))+(-(761/2000))+(-(1/2000)):ℝ):=Real.rpow_le_rpow_of_exponent_le pp (by norm_num)
      _ = p*p^(-(761/2000):ℝ)*p^(-(761/2000):ℝ)*p^(-(1/2000):ℝ):=by simp only [Real.rpow_add pr,Real.rpow_one]
      _ ≤ _:=by gcongr
  have y:1/(p*α*η)≤p^(-(1/5):ℝ):=by
    rw [←id];apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos pr _)
    calc
      _ ≤ p^(1+(-(761/2000))+(-(1/2000)):ℝ):=Real.rpow_le_rpow_of_exponent_le pp (by norm_num)
      _ = p*p^(-(761/2000):ℝ)*p^(-(1/2000):ℝ):=by simp only [Real.rpow_add pr,Real.rpow_one]
      _ ≤ _:=by gcongr
  linarith only [x,y,Real.rpow_le_rpow_of_exponent_le pp (show -(999/2000:ℝ)≤ -(1/5:ℝ) by norm_num)]

theorem hurwitz_hecke_variance_three_modes_power:
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] {K U:ℝ},
    (p:ℝ)^(31/100:ℝ)≤K→(p:ℝ)^(31/100:ℝ)≤U→
    let η:=(p:ℝ)^(-(1/2000):ℝ)
    let α:=η*K^2/p
    let β:=η*U^2/p
    let N:=⌈(5/2:ℝ)*p⌉₊
    let R:=⌊1/(η*α)⌋₊
    let S:=⌊1/(η*β)⌋₊
    η≤1/136→α≤1/8→β≤1/8→α*β≤η→
    hurwitzHeckeFrameVariance p α β η≤‖hurwitzActualZeroMode p N α β η-1‖+
      ‖hurwitzHeckeCentralAxis p N R S α β η‖/((p:ℝ)+1)^2+
      ‖hurwitzHeckeCentralBulk p N R S α β η‖/((p:ℝ)+1)^2+C*(p:ℝ)^(-(1/5):ℝ):=by
  obtain ⟨C,c0,vc⟩:=hurwitz_hecke_variance_main_modes
  refine ⟨3*C,by positivity,?_⟩
  intro p _ K U k u η α β N R S eh ah bh ab
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have po:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have ep:0<η:=Real.rpow_pos_of_pos pr _
  have nr:(5/2:ℝ)*p≤(N:ℝ):=Nat.le_ceil _
  have nn:N≤3*p:=Nat.ceil_le.mpr (by push_cast;linarith)
  have pn:2*p≤N:=by exact_mod_cast (show 2*(p:ℝ)≤N by linarith)
  obtain ⟨ap,bp,aw,bw,_⟩:=hurwitz_hecke_central_scale k u eh
  have cutoff:η⁻¹=(p:ℝ)^(1/2000:ℝ):=by dsimp only [η];rw [Real.rpow_neg pr.le,inv_inv]
  have floor (a:ℝ):⌊η⁻¹/a⌋₊≤⌊1/(η*a)⌋₊:=by rw [show η⁻¹/a=1/(η*a) by ring]
  have h:=vc p N R S (by omega) nn ap bp ah bh eh ab aw bw (le_refl η) cutoff.ge (floor α) (floor β)
  have dc:=hurwitz_hecke_diagonal_power po (hurwitz_hecke_bandwidth_lower pr k)
    (hurwitz_hecke_bandwidth_lower pr u) (le_refl η)
  change 1/(p*α*β*η)+1/(p*α*η)+(p:ℝ)^(-(999/2000):ℝ)≤_ at dc
  linarith only [h,mul_le_mul_of_nonneg_left dc c0]

end YoungWu
end

-- HeckeTrueSingleAxis
section
open Real Finset
open scoped Classical
namespace YoungWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

set_option maxHeartbeats 900000 in
noncomputable def hurwitzAxisDft (p q:ℕ) (α β η:ℝ) (r s:ℤ):ℂ:=
  if h:q=0 then 0 else
    let _:NeZero q:=⟨h⟩
    hurwitzPhysicalDFT p q α β η r s

set_option maxHeartbeats 900000 in
theorem hurwitz_hecke_true_single_axes:
    ∃C:ℝ,0≤C ∧ ∀(p Q M:ℕ),0<p→0<M→∀(S:Finset ℕ),S⊆Ioc 0 Q→
      (∀q∈S,q≠p→q.Coprime p)→∀(u:ℕ→ℤ),(∀m∈Icc 1 M,(u m).natAbs=m)→
      ∀ (I J:Finset ℕ) {α β η:ℝ},0<α→0<β→0<η→η≤1/32→α*β≤η→1≤α*p→1≤β*p→
      ‖∑q∈S,∑m∈Icc 1 M,
        ((if m∈I then hurwitzAxisDft p q α β η 0 (u m) else 0)*integerEstKloosterman q 0 (-((p:ℤ)^2)*u m)+
        (if m∈J then hurwitzAxisDft p q α β η (u m) 0 else 0)*integerEstKloosterman q (u m) 0)‖≤
        C/η*(Q*M*(log (2*M:ℝ))^2+p*M):=by
  obtain ⟨B,b0,raw⟩:=hurwitz_hecke_single_frequency_sum
  obtain ⟨A,a0,height⟩:=hurwitz_physical_dft_height
  refine ⟨(B+2)*A,by positivity,?_⟩
  intro p Q M pp mp S scope unit u ua I J α β η ap bp ep eh ab pa pb
  let w:=fun q m=>if m∈I then hurwitzAxisDft p q α β η 0 (u m) else 0
  let v:=fun q m=>if m∈J then hurwitzAxisDft p q α β η (u m) 0 else 0
  let f:=fun q m=>w q m*integerEstKloosterman q 0 (-((p:ℤ)^2)*u m)+v q m*integerEstKloosterman q (u m) 0
  let G:=fun q=>∑m∈Icc 1 M,f q m
  have aη:0≤A/η:=div_nonneg a0 ep.le
  have bnd (q:ℕ) (qp:0<q) (m:ℕ):‖w q m‖≤A/η ∧ ‖v q m‖≤A/η:=by
    let _:NeZero q:=⟨qp.ne'⟩
    dsimp only [w,v,hurwitzAxisDft]
    simp only [dite_eq_right qp.ne']
    constructor
    · split
      · exact height p q pp ap bp ep eh ab pa pb _ _
      · simpa only [norm_zero] using aη
    · split
      · exact height p q pp ap bp ep eh ab pa pb _ _
      · simpa only [norm_zero] using aη
  have regular:=raw p Q M mp (S.erase p) (fun q h=>scope (mem_erase.mp h).2)
    (fun q h=>unit q (mem_erase.mp h).2 (mem_erase.mp h).1) u ua w v aη
    (fun q h m _=>bnd q (mem_Ioc.mp (scope (mem_erase.mp h).2)).1 m)
  have singular:‖G p‖≤2*(A/η)*p*M:=by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑m∈Icc 1 M,2*(A/η)*p:=by
        apply sum_le_sum;intro m _
        have x:‖integerEstKloosterman p 0 (-((p:ℤ)^2)*u m)‖≤(p:ℝ):=
          (hurwitz_hecke_single_gcd pp _).1.trans (by exact_mod_cast Nat.gcd_le_left _ pp)
        have y:‖integerEstKloosterman p (u m) 0‖≤(p:ℝ):=
          (hurwitz_hecke_single_gcd pp _).2.trans (by exact_mod_cast Nat.gcd_le_left _ pp)
        apply (norm_add_le ..).trans;rw [norm_mul,norm_mul]
        linarith only [mul_le_mul (bnd p pp m).1 x (norm_nonneg _) aη,mul_le_mul (bnd p pp m).2 y (norm_nonneg _) aη]
      _ = _:=by simp [Nat.card_Icc];ring
  change ‖∑q∈S,G q‖≤_
  have h:‖∑q∈S,G q‖≤B*(A/η)*Q*M*(log (2*M:ℝ))^2+2*(A/η)*p*M:=by
    by_cases mem:p∈S
    · rw [←sum_erase_add _ _ mem];exact (norm_add_le ..).trans (add_le_add regular singular)
    · rw [erase_eq_of_notMem mem] at regular
      exact regular.trans (le_add_of_nonneg_right (by positivity))
  apply h.trans
  have l:0≤((Q:ℝ)*M*(log (2*M:ℝ))^2):=by positivity
  have k:0≤((p:ℝ)*M):=by positivity
  calc
    _ ≤ (B+2)*(A/η)*((Q:ℝ)*M*(log (2*M:ℝ))^2+p*M):=by
      nlinarith only [mul_nonneg (mul_nonneg b0 aη) k,mul_nonneg aη l]
    _ = _:=by ring
end YoungWu
end

-- HeckeLowAxes
section
open Real Finset
open scoped Classical
namespace YoungWu

open private dft_outside from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part045UniformAspectSlice
open private prime_not_div from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part043HeckeCongruenceSlice

noncomputable def hurwitzActualAxes (p N R S:ℕ) (α β η:ℝ):ℂ:=
  ∑i∈range N,
    ((∑s∈hurwitzHeckeLowModes (i+1) S,hurwitzPhysicalDFT p (i+1) α β η 0 s*estKloosterman 0 (-(p:ZMod (i+1))^2*s))+
    ∑r∈hurwitzHeckeLowModes (i+1) R,hurwitzPhysicalDFT p (i+1) α β η r 0*estKloosterman r (-(p:ZMod (i+1))^2*0))

private theorem pad (M L:ℕ) (le:L≤M) (f h:ℕ→ℂ):
    (∑m∈Icc 1 M,(if m∈Icc 1 L then f m else 0)*h m)=∑m∈Icc 1 L,f m*h m:=by
  let T:=Icc 1 L
  let U:=Icc 1 M
  have sub:T⊆U:=Icc_subset_Icc le_rfl le
  let g:=fun m=> (if m∈T then f m else 0)*h m
  change (∑m∈U,g m)=_
  rw [←sum_subset sub (fun m _ no=>by simp only [g,ite_eq_right no,zero_mul])]
  apply sum_congr rfl;intro m hm;simp [g,hm]

theorem hurwitz_hecke_low_axes:
    ∃C:ℝ,0≤C ∧ ∀(p N M R S:ℕ) [Fact p.Prime],0<M→R≤M→S≤M→4*R<p→4*S<p→
      ∀{α β η:ℝ},0<α→0<β→0<η→η≤1/136→α*β≤η→1≤α*p→1≤β*p→
      ‖hurwitzActualAxes p N R S α β η‖≤
        C/η*(N*M*(log (2*M:ℝ))^2+p*M):=by
  obtain ⟨B,b0,W⟩:=hurwitz_hecke_true_single_axes
  refine ⟨2*B,by positivity,?_⟩
  intro p N M R S _ mp rm sm rc sc α β η ap bp ep small ab pa pb
  have pp:0<p:=(Fact.out:p.Prime).pos
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  let Q:=(Icc 1 N).filter (fun q=>p≤2*q ∧ q<2*p)
  let f:=fun q (n:ℤ)=>hurwitzAxisDft p q α β η 0 n*integerEstKloosterman q 0 (-((p:ℤ)^2)*n)
  let g:=fun q (n:ℤ)=>hurwitzAxisDft p q α β η n 0*integerEstKloosterman q n 0
  let Z:=fun q (u:ℕ→ℤ)=>(∑m∈Icc 1 S,f q (u m))+∑m∈Icc 1 R,g q (u m)
  let plus:=fun m:ℕ=>(m:ℤ)
  let minus:=fun m:ℕ=>-(m:ℤ)
  have bound (u:ℕ→ℤ) (ua:∀m∈Icc 1 M,(u m).natAbs=m):
      ‖∑q∈Q,Z q u‖≤B/η*(N*M*(log (2*M:ℝ))^2+p*M):=by
    have z:=W p N M pp mp Q (filter_subset .. |>.trans (fun q h=>mem_Ioc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2⟩))
      (fun q h ne=> ((Fact.out:p.Prime).coprime_iff_not_dvd.mpr (prime_not_div (mem_Icc.mp (mem_filter.mp h).1).1 (mem_filter.mp h).2.2 ne)).symm)
      u ua (Icc 1 S) (Icc 1 R) ap bp ep (by linarith) ab pa pb
    simp_rw [sum_add_distrib,pad M S sm,pad M R rm] at z
    rw [←sum_add_distrib] at z
    exact z
  let row:=fun q:ℕ=>if q∈Q then Z q plus+Z q minus else 0
  have step (i:ℕ) (hi:i∈range N):
    (∑s∈hurwitzHeckeLowModes (i+1) S,hurwitzPhysicalDFT p (i+1) α β η 0 s*estKloosterman 0 (-(p:ZMod (i+1))^2*s))+
    (∑r∈hurwitzHeckeLowModes (i+1) R,hurwitzPhysicalDFT p (i+1) α β η r 0*estKloosterman r (-(p:ZMod (i+1))^2*0))=row (i+1):=by
    by_cases near:p≤2*(i+1) ∧ i+1<2*p
    · have mem:i+1∈Q:=mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩,near⟩
      rw [show row (i+1)=_ from ite_eq_left mem,sum_lifts (M:=S) (by omega),sum_lifts (M:=R) (by omega),sum_signed S,sum_signed R]
      dsimp only [Z,plus,minus,f,g]
      simp only [hurwitzAxisDft,integerEstKloosterman,Nat.add_one_ne_zero,dite_false,Int.cast_zero,Int.cast_mul,Int.cast_neg,Int.cast_pow,Int.cast_natCast,mul_zero]
      abel
    · have mem:i+1∉Q:=fun h=>near (mem_filter.mp h).2
      have bad:17 < |(((i+1:ℕ):ℝ)/p-1)/η|:=by
        rw [abs_div,abs_of_pos ep,lt_div_iff₀ ep]
        push Not at near
        by_cases upper:2*p ≤ i+1
        · have e:2≤((i+1:ℕ):ℝ)/p:=(le_div_iff₀ pr).mpr (by exact_mod_cast upper)
          linarith only [e,le_abs_self (((i+1:ℕ):ℝ)/p-1),small]
        · have n:2*(i+1)<p:=by by_contra h;exact upper (near (by omega))
          have e:((i+1:ℕ):ℝ)/p<1/2:=(div_lt_iff₀ pr).mpr (by
            have t:(2:ℝ)*((i+1:ℕ):ℝ)<p:=by exact_mod_cast n
            linarith only [t])
          linarith only [e,neg_le_abs (((i+1:ℕ):ℝ)/p-1),small]
      simp [row,mem,dft_outside pp ap bp ep small ab bad]
  have eq:hurwitzActualAxes p N R S α β η=(∑q∈Q,Z q plus)+(∑q∈Q,Z q minus):=by
    unfold hurwitzActualAxes
    rw [sum_congr rfl step,←sum_add_distrib]
    have h:(∑i∈range N,row (i+1))=∑q∈Icc 1 N,row q:=by
      rw [←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range];simp [Nat.add_comm]
    rw [h];dsimp only [row];rw [←sum_filter];apply sum_congr _ (fun _ _=>rfl)
    ext q;simp [Q,and_assoc];tauto
  rw [eq];apply (norm_add_le ..).trans
  exact (add_le_add (bound plus (by simp [plus])) (bound minus (by simp [minus]))).trans_eq (by ring)
end YoungWu
end

-- HeckeAxisSaving
section
open Real Finset
open scoped Classical
namespace YoungWu
open private polylog_loss from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices

theorem hurwitz_hecke_axis_saving:
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] {K U:ℝ},(p:ℝ)^(31/100:ℝ)≤K→(p:ℝ)^(31/100:ℝ)≤U→
      let η:=(p:ℝ)^(-(1/2000):ℝ)
      let α:=η*K^2/p
      let β:=η*U^2/p
      let R:=⌊1/(η*α)⌋₊
      let S:=⌊1/(η*β)⌋₊
      η≤1/136→α*β≤η→‖hurwitzActualAxes p ⌈(5/2:ℝ)*p⌉₊ R S α β η‖/((p:ℝ)+1)^2≤C*(p:ℝ)^(-(1/5):ℝ):=by
  obtain ⟨H,h0,W⟩:=hurwitz_hecke_low_axes
  obtain ⟨B,b0,loss⟩:=polylog_loss 2 (by norm_num:0<(1/10:ℝ))
  let C:=H*(12*B+1)
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro p _ K U k u η α β R S small ab
  have pp:= (Fact.out:p.Prime).pos
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  have p1:1≤(p:ℝ):=by exact_mod_cast pp
  have ep:0<η:=rpow_pos_of_pos pr _
  let X:=(p:ℝ)^(381/1000:ℝ)
  let M:=max 1 (max R S)
  let N:=⌈(5/2:ℝ)*p⌉₊
  obtain ⟨ap,bp,pa,pb,rx,sx,rc,sc,_⟩:=hurwitz_hecke_central_scale k u small
  have m1:1≤M:=le_max_left ..
  have mp:0<(M:ℝ):=by exact_mod_cast m1
  have mx:(M:ℝ)≤X:=by simp only [M,Nat.cast_max,Nat.cast_one,max_le_iff];exact ⟨one_le_rpow p1 (by norm_num),rx,sx⟩
  have cap:X≤(p:ℝ):=(rpow_le_rpow_of_exponent_le p1 (show (381/1000:ℝ)≤1 by norm_num)).trans_eq (rpow_one _)
  have np:(N:ℝ)≤3*(p:ℝ):=by
    have b:N≤3*p:=Nat.ceil_le.mpr (by push_cast;linarith)
    exact_mod_cast b
  have l0:0≤log (2*(M:ℝ)):=log_nonneg (by
    have a:1≤(M:ℝ):=by exact_mod_cast m1
    linarith only [a])
  have cmp:log (2*(M:ℝ))≤2*(1+log (p:ℝ)):=by
    rw [log_mul (by norm_num) mp.ne']
    have h:=log_le_log mp (mx.trans cap)
    have h2:=log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))
    linarith only [h,h2,log_nonneg p1]
  let P:=(p:ℝ)^(1/10:ℝ)
  have l:(log (2*(M:ℝ)))^2≤4*B*P:=by
    calc
      _≤(2*(1+log (p:ℝ)))^2:=pow_le_pow_left₀ l0 cmp _
      _=4*(1+log (p:ℝ))^2:=by ring
      _≤_:= (mul_le_mul_of_nonneg_left (loss p1) (by norm_num:0≤(4:ℝ))).trans_eq (by ring)
  have prod0:0≤X:=rpow_nonneg pr.le _
  have prod1:1≤P:=one_le_rpow p1 (by norm_num)
  have raw:=W p N M R S m1 ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..))
    rc sc ap bp ep small ab pa pb
  apply (div_le_iff₀ (by positivity)).mpr
  apply raw.trans
  have sum:(N:ℝ)*M*(log (2*M:ℝ))^2+p*M≤(12*B+1)*p*X*P:=by
    have a: (N:ℝ)*M*(log (2*M:ℝ))^2≤3*p*X*(4*B*P):=by gcongr
    have b: (p:ℝ)*M≤(p:ℝ)*X*P:=(mul_le_mul_of_nonneg_left mx pr.le).trans (le_mul_of_one_le_right (by positivity) prod1)
    nlinarith only [a,b]
  have ex:η⁻¹*(p:ℝ)*X*P≤(p:ℝ)^(-(1/5):ℝ)*((p:ℝ)+1)^2:=by
    have h:η⁻¹=(p:ℝ)^(1/2000:ℝ):=by dsimp only [η];rw [rpow_neg pr.le,inv_inv]
    calc
      _=(p:ℝ)^(1/2000+1+381/1000+1/10:ℝ):=by dsimp only [X,P];rw [h,rpow_add pr,rpow_add pr,rpow_add pr,rpow_one]
      _≤(p:ℝ)^(-(1/5)+2:ℝ):=rpow_le_rpow_of_exponent_le p1 (by norm_num)
      _≤_:=by rw [rpow_add pr,rpow_two];gcongr;linarith
  calc
    _≤H/η*((12*B+1)*p*X*P):=mul_le_mul_of_nonneg_left sum (by positivity)
    _=C*(η⁻¹*(p:ℝ)*X*P):=by dsimp only [C];ring
    _≤_:= (mul_le_mul_of_nonneg_left ex (by dsimp only [C];positivity)).trans_eq (by ring)
end YoungWu
end

-- HeckeFrameSaving
section
open Real
namespace YoungWu

theorem hurwitz_hecke_variance_bulk_remainder:
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] {K U:ℝ},
    (p:ℝ)^(31/100:ℝ)≤K→(p:ℝ)^(31/100:ℝ)≤U→
    let η:=(p:ℝ)^(-(1/2000):ℝ)
    let α:=η*K^2/p
    let β:=η*U^2/p
    let N:=⌈(5/2:ℝ)*p⌉₊
    let R:=⌊1/(η*α)⌋₊
    let S:=⌊1/(η*β)⌋₊
    η≤1/136→α≤1/8→β≤1/8→α*β≤η→
    hurwitzHeckeFrameVariance p α β η≤‖hurwitzHeckeCentralBulk p N R S α β η‖/((p:ℝ)+1)^2+
      C*(p:ℝ)^(-(1/5):ℝ):=by
  obtain ⟨H,h0,est⟩:=hurwitz_hecke_variance_three_modes_power
  obtain ⟨A,a0,axes⟩:=hurwitz_hecke_axis_saving
  obtain ⟨Z,z0,zero⟩:=hurwitz_hecke_zero_saving
  refine ⟨Z+A+H,by positivity,?_⟩
  intro p _ K U hk hu η α β N R S sm ah bh ab
  have v:=est p hk hu sm ah bh ab
  have a:‖hurwitzHeckeCentralAxis p N R S α β η‖/((p:ℝ)+1)^2≤A*(p:ℝ)^(-(1/5):ℝ):=
    axes p hk hu sm ab
  have z:‖hurwitzActualZeroMode p N α β η-1‖≤Z*(p:ℝ)^(-(1/5):ℝ):=zero p hk hu sm ab
  change hurwitzHeckeFrameVariance p α β η≤‖hurwitzActualZeroMode p N α β η-1‖+
      ‖hurwitzHeckeCentralAxis p N R S α β η‖/((p:ℝ)+1)^2+
      ‖hurwitzHeckeCentralBulk p N R S α β η‖/((p:ℝ)+1)^2+
      H*(p:ℝ)^(-(1/5):ℝ) at v
  linarith only [v,a,z]

theorem hurwitz_hecke_variance_power:
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] {K U:ℝ},
    (p:ℝ)^(31/100:ℝ)≤K→(p:ℝ)^(31/100:ℝ)≤U→
    let η:=(p:ℝ)^(-(1/2000):ℝ)
    let α:=η*K^2/p
    let β:=η*U^2/p
    η≤1/136→α≤1/8→β≤1/8→α*β≤η→
    hurwitzHeckeFrameVariance p α β η≤C*(p:ℝ)^(-(1/10):ℝ):=by
  obtain ⟨H,h0,est⟩:=hurwitz_hecke_variance_bulk_remainder
  obtain ⟨B,b0,bulk⟩:=hurwitz_hecke_true_central_saving
  refine ⟨H+B,by positivity,?_⟩
  intro p _ K U hk hu η α β sm ah bh ab
  let N:=⌈(5/2:ℝ)*p⌉₊
  let R:=⌊1/(η*α)⌋₊
  let S:=⌊1/(η*β)⌋₊
  have v:=est p hk hu sm ah bh ab
  have b:‖hurwitzHeckeCentralBulk p N R S α β η‖/((p:ℝ)+1)^2≤B*(p:ℝ)^(-(1/10):ℝ):=
    bulk p hk hu sm ab
  change hurwitzHeckeFrameVariance p α β η≤‖hurwitzHeckeCentralBulk p N R S α β η‖/((p:ℝ)+1)^2+
      H*(p:ℝ)^(-(1/5):ℝ) at v
  have po:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have r:=Real.rpow_le_rpow_of_exponent_le po (show -(1/5:ℝ)≤ -(1/10:ℝ) by norm_num)
  linarith only [v,b,mul_le_mul_of_nonneg_left r h0]

end YoungWu
end

-- OrbitGainBand
section
open Real
namespace YoungWu

structure HurwitzOrbitBand (p : ℕ) (t α β η : ℝ) : Prop where
  tp : 0 < t
  ht : t ≤ 1/2000
  ap : 0 < α
  bp : 0 < β
  ep : 0 < η
  a : α ≤ η
  b : β ≤ η
  sm : η ≤ 1/136
  et : η = (p:ℝ)^(-t)
  prod : 1/(η*α)*(1/(η*β)) ≤ (p:ℝ)^(6/7+4*t)

theorem hurwitz_orbit_product_cutoff {p K U t d : ℝ} (pp : 0 < p)
    (kp : 0 < K) (up : 0 < U) (ku : p^(1-d) ≤ K*U) :
    let η := p^(-t)
    let α := η*K^2/p
    let β := η*U^2/p
    let X := p^(d+2*t)
    (1/(η*α))*(1/(η*β)) ≤ X^2 := by
  intro η α β X
  have ep : 0 < η := Real.rpow_pos_of_pos pp _
  have xp : 0 < X := Real.rpow_pos_of_pos pp _
  have la : p ≤ η^2*(K*U)*X := by
    calc
      _ = η^2*p^(1-d)*X := by
        dsimp only [η,X]
        rw [← rpow_mul_natCast pp.le,← rpow_add pp,← rpow_add pp]
        push_cast
        ring_nf
        simp
      _ ≤ _ := by gcongr
  have sq := (sq_le_sq₀ pp.le (by positivity)).mpr la
  dsimp only [α,β]
  field_simp
  nlinarith only [sq]

theorem hurwitz_orbit_band {p : ℕ} [Fact p.Prime] {K U t : ℝ}
    (tp : 0 < t) (ht : t ≤ 1/2000) (kp : 0 < K) (up : 0 < U)
    (kh : K ≤ √(p:ℝ)) (uh : U ≤ √(p:ℝ)) (ku : (p:ℝ)^(4/7:ℝ) ≤ K*U)
    (sm : (p:ℝ)^(-t) ≤ 1/136) :
    let η := (p:ℝ)^(-t)
    HurwitzOrbitBand p t (η*K^2/p) (η*U^2/p) η := by
  intro η
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have ep : 0 < η := Real.rpow_pos_of_pos pp _
  have lim {x : ℝ} (lo : 0 < x) (hi : x ≤ √(p:ℝ)) : η*x^2/p ≤ η :=
    (div_le_iff₀ pp).mpr (mul_le_mul_of_nonneg_left
      (((sq_le_sq₀ lo.le (sqrt_nonneg _)).mpr hi).trans_eq (sq_sqrt pp.le)) ep.le)
  refine ⟨tp,ht,by positivity,by positivity,ep,lim kp kh,lim up uh,sm,rfl,?_⟩
  have cut := hurwitz_orbit_product_cutoff (d:=3/7) (t:=t) pp kp up (by norm_num;exact ku)
  apply cut.trans_eq
  rw [← rpow_mul_natCast pp.le]
  push_cast
  ring_nf

namespace HurwitzOrbitBand
variable {p : ℕ} [Fact p.Prime] {t α β η : ℝ} (h : HurwitzOrbitBand p t α β η)
include h

theorem ab : α*β ≤ η :=
  (mul_le_mul h.a h.b h.bp.le h.ep.le).trans (mul_le_of_le_one_right h.ep.le (by linarith [h.sm]))

theorem common :
    let X := (p:ℝ)^(6/7+4*t)
    let R := ⌊1/(η*α)⌋₊
    let S := ⌊1/(η*β)⌋₊
    1 ≤ α*p ∧ 1 ≤ β*p ∧ (R:ℝ) ≤ X ∧ (S:ℝ) ≤ X ∧ 4*R < p ∧ 4*S < p ∧
    η*α*R ≤ 1 ∧ η*β*S ≤ 1 ∧ X ≤ p ∧ 1/(p*α*β*η) ≤ X/p ∧
    1/(p*α*η) ≤ X/p ∧ 1/(p*α) ≤ X/p ∧ 1/(p*β) ≤ X/p := by
  intro X R S
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have po : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out:p.Prime).one_le
  have xp : 0 < X := Real.rpow_pos_of_pos pp _
  have ep := h.ep
  have e1 : η ≤ 1 := by linarith [h.sm]
  have inv : 136 ≤ (p:ℝ)^t := by
    rw [show (p:ℝ)^t = η⁻¹ by rw [h.et,Real.rpow_neg pp.le,inv_inv],← one_div,le_div_iff₀ ep]
    linarith [h.sm]
  have cap : 4*X < (p:ℝ) := by
    have cmp := rpow_le_rpow_of_exponent_le po (show t ≤ (1/7-4*t:ℝ) by linarith [h.ht])
    have mul : (p:ℝ)^(1/7-4*t)*X = p := by
      dsimp only [X]; rw [← rpow_add pp]; ring_nf; simp
    exact (mul_lt_mul_of_pos_right (show 4 < (p:ℝ)^(1/7-4*t) by linarith only [cmp,inv]) xp).trans_eq mul
  have xp' : X ≤ (p:ℝ) := by linarith
  have single {a b : ℝ} (ap : 0 < a) (bp : 0 < b) (bh : b ≤ η)
      (prod : 1/(η*a)*(1/(η*b)) ≤ X) :
      let M := ⌊1/(η*a)⌋₊
      1 ≤ a*p ∧ (M:ℝ) ≤ X ∧ 4*M < p ∧ η*a*M ≤ 1 ∧
      1/(p*a*η) ≤ X/p ∧ 1/(p*a) ≤ X/p := by
    intro M
    have ob : 1 ≤ 1/(η*b) := by
      rw [le_div_iff₀ (mul_pos ep bp),one_mul]
      exact (mul_le_of_le_one_right ep.le (bh.trans e1)).trans e1
    have rx : 1/(η*a) ≤ X := (le_mul_of_one_le_right (by positivity) ob).trans prod
    have ra : 1/a ≤ X := (one_div_le_one_div_of_le (mul_pos ep ap)
      (mul_le_of_le_one_left ap.le e1)).trans rx
    have mesh : 1 ≤ a*p := by simpa only [mul_comm] using (div_le_iff₀ ap).mp (ra.trans xp')
    have fl : (M:ℝ) ≤ 1/(η*a) := Nat.floor_le (by positivity)
    have lim : 4*M < p := by
      have w : (4:ℝ)*(M:ℝ) < p := (mul_le_mul_of_nonneg_left (fl.trans rx) (by norm_num : (0:ℝ) ≤ 4)).trans_lt cap
      exact_mod_cast w
    have sc : η*a*M ≤ 1 := by simpa only [mul_comm] using (le_div_iff₀ (mul_pos ep ap)).mp fl
    refine ⟨mesh,fl.trans rx,lim,sc,?_,?_⟩
    · exact (show 1/(p*a*η) = 1/(η*a)/p by ring).le.trans (div_le_div_of_nonneg_right rx pp.le)
    · exact (show 1/(p*a) = 1/a/p by ring).le.trans (div_le_div_of_nonneg_right ra pp.le)
  obtain ⟨pa,rx,rm,ru,ea,aa⟩ := single h.ap h.bp h.b h.prod
  obtain ⟨pb,sx,sm,su,_,bb⟩ := single h.bp h.ap h.a (by rw [mul_comm]; exact h.prod)
  refine ⟨pa,pb,rx,sx,rm,sm,ru,su,xp',?_,ea,aa,bb⟩
  have ap := h.ap
  have bp := h.bp
  calc
    _ = 1/(η*α)*(1/(η*β))*η/p := by field_simp
    _ ≤ X/p := div_le_div_of_nonneg_right ((mul_le_of_le_one_right (by positivity) e1).trans h.prod) pp.le

end HurwitzOrbitBand
end YoungWu
end

-- OrbitGainCentral
section
open Real Finset
namespace YoungWu

open private polylog_loss from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices


private theorem orbit_budget {t : ℝ} (tp : 0 < t) (d : ℝ) :
    ∃C:ℝ,0≤C ∧ ∀ (p:ℕ),0<p →
    let η:=(p:ℝ)^(-t)
    let X:=(p:ℝ)^(d+2*t)
    (((Nat.log 2 p + 1:ℕ):ℝ)^2 * ((p:ℝ)^4)^t * (p:ℝ)^t *
        η⁻¹^9 * X * p * Real.sqrt p * (1+Real.log p)) ≤
      C*(p:ℝ)^(d-1/2+17*t)*((p:ℝ)+1)^2 := by
  obtain ⟨D,dp,h⟩:=polylog_loss 3 tp
  let c:=1+1/log 2
  have cp:0<c:=by dsimp only [c];have:=log_pos (by norm_num : (1:ℝ)<2);positivity
  refine ⟨c^2*D,by positivity,?_⟩
  intro p pn η X
  have pp:0<(p:ℝ):=by exact_mod_cast pn
  have po:1≤(p:ℝ):=by exact_mod_cast pn
  have lp:0≤1+log (p:ℝ):=by linarith [log_nonneg po]
  have levels:((Nat.log 2 p+1:ℕ):ℝ)^2*(1+log (p:ℝ))≤c^2*D*(p:ℝ)^t:=by
    calc
      _ ≤ (c*(1+log (p:ℝ)))^2*(1+log (p:ℝ)):=by gcongr;exact log_levels pn
      _ = c^2*(1+log (p:ℝ))^3:=by ring
      _ ≤ c^2*(D*(p:ℝ)^t):=mul_le_mul_of_nonneg_left (h po) (sq_nonneg _)
      _ = _:=by ring
  let W:=((p:ℝ)^4)^t*(p:ℝ)^t*η⁻¹^9*X*p*Real.sqrt p
  have wp:0≤W:=by dsimp only [W,η,X];positivity
  have exp:(p:ℝ)^t*W ≤ (p:ℝ)^(d-1/2+17*t)*((p:ℝ)+1)^2:=by
    have inv:η⁻¹=(p:ℝ)^t:=by dsimp only [η];rw [rpow_neg pp.le,inv_inv]
    have left:(p:ℝ)^t*W=(p:ℝ)^(d-1/2+17*t+2):=by
      dsimp only [W,X]
      rw [inv,←rpow_mul_natCast pp.le,←rpow_natCast_mul pp.le,sqrt_eq_rpow]
      conv_lhs => arg 2;arg 1;arg 2;rw [←rpow_one (p:ℝ)]
      simp only [←rpow_add pp];push_cast;ring_nf
    rw [left]
    calc
      _ = (p:ℝ)^(d-1/2+17*t)*(p:ℝ)^2:=by rw [rpow_add pp _ 2,rpow_two]
      _ ≤ _:=by gcongr;linarith
  calc
    _ = (((Nat.log 2 p+1:ℕ):ℝ)^2*(1+log (p:ℝ)))*W:=by dsimp only [W];ring
    _ ≤ (c^2*D*(p:ℝ)^t)*W:=mul_le_mul_of_nonneg_right levels wp
    _ = c^2*D*((p:ℝ)^t*W):=by ring
    _ ≤ c^2*D*((p:ℝ)^(d-1/2+17*t)*((p:ℝ)+1)^2):=mul_le_mul_of_nonneg_left exp (by positivity)
    _ = _:=by ring

theorem hurwitz_orbit_central {t d : ℝ} (tp : 0 < t) (dh : d ≤ 3/7) :
    ∃C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] {α β η : ℝ},
    HurwitzOrbitBand p t α β η →
    1/(η*α)*(1/(η*β)) ≤ ((p:ℝ)^(d+2*t))^2 →
    let R := ⌊1/(η*α)⌋₊
    let S := ⌊1/(η*β)⌋₊
    ‖hurwitzHeckeCentralBulk p ⌈(5/2:ℝ)*(p:ℝ)⌉₊ R S α β η‖/((p:ℝ)+1)^2 ≤
      C*(p:ℝ)^(d-1/2+17*t) := by
  obtain ⟨B,b0,bd⟩:=hurwitz_hecke_product_dyadic tp
  obtain ⟨D,d0,cost⟩:=orbit_budget tp d
  refine ⟨2*B*D,by positivity,?_⟩
  intro p _ α β η h bound R S
  have pn:0<p:=(Fact.out:p.Prime).pos
  have pp:0<(p:ℝ):=by exact_mod_cast pn
  have ap:=h.ap
  have bp:=h.bp
  have ep:=h.ep
  have sm:=h.sm
  have ab:=h.ab
  let X:=(p:ℝ)^(d+2*t)
  have xp:0≤X:=Real.rpow_nonneg pp.le _
  obtain ⟨aw,bw,_,_,rm,sm',rx,sy,cap,_⟩:=h.common
  have xx:X^2≤p:=by
    apply le_trans _ cap
    dsimp only [X];rw [←rpow_mul_natCast pp.le]
    apply rpow_le_rpow_of_exponent_le (show 1≤(p:ℝ) by exact_mod_cast pn)
    push_cast;linarith
  have fr:(R:ℝ)≤1/(η*α):=Nat.floor_le (by positivity)
  have fs:(S:ℝ)≤1/(η*β):=Nat.floor_le (by positivity)
  let Z:=hurwitzHeckeRetainedPairs R S
  let total (τ:ℤ):=∑z∈Z,∑i∈range ⌈(5/2:ℝ)*(p:ℝ)⌉₊,hurwitzHeckeSpectrumTerm p i α β η τ z
  have mem (z:ℕ×ℤ) (zs:z∈Z):0<z.1 ∧ 0<z.2.natAbs ∧ z.1<p ∧ z.2.natAbs≤p ∧
      (z.1:ℝ)*(z.2.natAbs:ℝ)≤X^2 ∧ η*α*(z.2.natAbs:ℝ)≤1 ∧ η*β*(z.1:ℝ)≤1:=by
    obtain ⟨zz,zz'⟩:=mem_product.mp zs
    obtain ⟨zpos,cap⟩:=mem_Icc.mp zz
    obtain ⟨nz,rcap⟩:=(lift_mem ..).mp zz'
    have sr:(z.1:ℝ)≤S:=by exact_mod_cast cap
    have rr:(z.2.natAbs:ℝ)≤R:=by exact_mod_cast rcap
    change 4*R<p at rm;change 4*S<p at sm'
    have prod:(z.1:ℝ)*(z.2.natAbs:ℝ)≤X^2:=
      (mul_le_mul (sr.trans fs) (rr.trans fr) (by positivity) (by positivity)).trans
        ((mul_comm (1/(η*β)) (1/(η*α))).le.trans bound)
    exact ⟨zpos,by omega,by omega,by omega,prod,
      (mul_le_mul_of_nonneg_left rr (mul_pos ep ap).le).trans rx,(mul_le_mul_of_nonneg_left sr (mul_pos ep bp).le).trans sy⟩
  have each (τ:ℤ) (sign:τ=1∨τ= -1):‖total τ‖≤B*D*(p:ℝ)^(d-1/2+17*t)*((p:ℝ)+1)^2:=by
    apply (bd p ap bp ep sm ab aw bw xp xx Z sign mem).trans
    calc
      _ = B*(((Nat.log 2 p+1:ℕ):ℝ)^2*((p:ℝ)^4)^t*(p:ℝ)^t*
        η⁻¹^9*X*p*Real.sqrt p*(1+Real.log p)):=by ring
      _ ≤ B*(D*(p:ℝ)^(d-1/2+17*t)*((p:ℝ)+1)^2):=by rw [h.et]; exact mul_le_mul_of_nonneg_left (cost p pn) b0
      _ = _:=by ring
  apply (div_le_iff₀ (by positivity : 0<((p:ℝ)+1)^2)).mpr
  unfold hurwitzHeckeCentralBulk hurwitzHeckeFreqTerm
  rw [hurwitz_hecke_central_mode_window pn rm sm' ap bp ep sm ab]
  change ‖total 1+total (-1)‖≤_
  apply (norm_add_le ..).trans
  linarith only [each 1 (Or.inl rfl),each (-1) (Or.inr rfl)]

end YoungWu
end

-- OrbitGainAxes
section
open Real Finset
open scoped Classical
namespace YoungWu
open private polylog_loss from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices

theorem hurwitz_orbit_axes {t:ℝ} (tp:0<t) :
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] {α β η:ℝ}, HurwitzOrbitBand p t α β η →
      let R:=⌊1/(η*α)⌋₊
      let S:=⌊1/(η*β)⌋₊
      ‖hurwitzActualAxes p ⌈(5/2:ℝ)*p⌉₊ R S α β η‖/((p:ℝ)+1)^2≤C*(p:ℝ)^(-1/7+6*t):=by
  obtain ⟨H,h0,W⟩:=hurwitz_hecke_low_axes
  obtain ⟨B,b0,loss⟩:=polylog_loss 2 tp
  let C:=H*(12*B+1)
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro p _ α β η h R S
  have pp:= (Fact.out:p.Prime).pos
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  have p1:1≤(p:ℝ):=by exact_mod_cast pp
  have ep:=h.ep
  let X:=(p:ℝ)^(6/7+4*t:ℝ)
  let M:=max 1 (max R S)
  let N:=⌈(5/2:ℝ)*p⌉₊
  obtain ⟨pa,pb,rx,sx,rc,sc,_,_,cap,_⟩:=h.common
  have m1:1≤M:=le_max_left ..
  have mp:0<(M:ℝ):=by exact_mod_cast m1
  have mx:(M:ℝ)≤X:=by simp only [M,Nat.cast_max,Nat.cast_one,max_le_iff];exact ⟨one_le_rpow p1 (by linarith),rx,sx⟩
  have np:(N:ℝ)≤3*(p:ℝ):=by
    have b:N≤3*p:=Nat.ceil_le.mpr (by push_cast;linarith)
    exact_mod_cast b
  have l0:0≤log (2*(M:ℝ)):=log_nonneg (by
    have a:1≤(M:ℝ):=by exact_mod_cast m1
    linarith only [a])
  have cmp:log (2*(M:ℝ))≤2*(1+log (p:ℝ)):=by
    rw [log_mul (by norm_num) mp.ne']
    have h:=log_le_log mp (mx.trans cap)
    have h2:=log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))
    linarith only [h,h2,log_nonneg p1]
  let P:=(p:ℝ)^t
  have l:(log (2*(M:ℝ)))^2≤4*B*P:=by
    calc
      _≤(2*(1+log (p:ℝ)))^2:=pow_le_pow_left₀ l0 cmp _
      _=4*(1+log (p:ℝ))^2:=by ring
      _≤_:= (mul_le_mul_of_nonneg_left (loss p1) (by norm_num:0≤(4:ℝ))).trans_eq (by ring)
  have prod0:0≤X:=rpow_nonneg pr.le _
  have prod1:1≤P:=one_le_rpow p1 (by linarith)
  have raw:=W p N M R S m1 ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..))
    rc sc h.ap h.bp ep h.sm h.ab pa pb
  apply (div_le_iff₀ (by positivity)).mpr
  apply raw.trans
  have sum:(N:ℝ)*M*(log (2*M:ℝ))^2+p*M≤(12*B+1)*p*X*P:=by
    have a: (N:ℝ)*M*(log (2*M:ℝ))^2≤3*p*X*(4*B*P):=by gcongr
    have b: (p:ℝ)*M≤(p:ℝ)*X*P:=(mul_le_mul_of_nonneg_left mx pr.le).trans (le_mul_of_one_le_right (by positivity) prod1)
    nlinarith only [a,b]
  have ex:η⁻¹*(p:ℝ)*X*P≤(p:ℝ)^(-1/7+6*t)*((p:ℝ)+1)^2:=by
    have e:η⁻¹=(p:ℝ)^t:=by rw [h.et,rpow_neg pr.le,inv_inv]
    calc
      _=(p:ℝ)^(t+1+(6/7+4*t)+t:ℝ):=by dsimp only [X,P];rw [e, rpow_add pr (t+1+(6/7+4*t)) t,rpow_add pr (t+1) (6/7+4*t),rpow_add pr t 1,rpow_one]
      _≤(p:ℝ)^(-1/7+6*t+2:ℝ):=rpow_le_rpow_of_exponent_le p1 (by linarith)
      _≤_:=by rw [rpow_add pr _ 2,rpow_two];gcongr;linarith
  calc
    _≤H/η*((12*B+1)*p*X*P):=mul_le_mul_of_nonneg_left sum (by positivity)
    _=C*(η⁻¹*(p:ℝ)*X*P):=by dsimp only [C];ring
    _≤_:= (mul_le_mul_of_nonneg_left ex (by dsimp only [C];positivity)).trans_eq (by ring)

theorem hurwitz_orbit_zero {t:ℝ} (tp:0<t) :
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] {α β η:ℝ}, HurwitzOrbitBand p t α β η →
      ‖hurwitzActualZeroMode p ⌈(5/2:ℝ)*p⌉₊ α β η-1‖≤C*(p:ℝ)^(-1/7+6*t):=by
  obtain ⟨H,h0,hw⟩:=hurwitz_hecke_true_zero
  obtain ⟨B,b0,loss⟩:=polylog_loss 1 tp
  let c:ℝ:=3+log 3
  have c1:1≤c:=by dsimp [c];linarith only [log_nonneg (show 1≤(3:ℝ) by norm_num)]
  refine ⟨H*(c*B+2),by positivity [c1.trans' zero_le_one],?_⟩
  intro p _ α β η h
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  obtain ⟨pa,pb,_,_,_,_,_,_,_,_,_,xa,xb⟩ := h.common
  have raw:=hw p (Fact.out:p.Prime).pos h.ap h.bp h.ep h.sm h.ab pa pb
  have eqn:(p:ℝ)*η=(p:ℝ)^(1-t):=by rw [h.et,sub_eq_add_neg,rpow_add pp,rpow_one]
  have lw:3+log (3*(p:ℝ))≤c*B*(p:ℝ)^t:=by
    rw [log_mul (by norm_num) pp.ne']
    have q:=loss p1;rw [pow_one] at q
    calc
      _≤c*(1+log (p:ℝ)):=by dsimp only [c];nlinarith only [mul_nonneg (sub_nonneg.mpr c1) (log_nonneg p1)]
      _≤_:= (mul_le_mul_of_nonneg_left q (zero_le_one.trans c1)).trans_eq (by ring)
  have rad:(3+log (3*(p:ℝ)))/(p*η)≤c*B*(p:ℝ)^(-1/7+6*t):=by
    rw [eqn]
    calc
      _≤(c*B*(p:ℝ)^t)/(p:ℝ)^(1-t:ℝ):=div_le_div_of_nonneg_right lw (by positivity)
      _=c*B*(p:ℝ)^(t-(1-t):ℝ):=by rw [rpow_sub pp t (1-t:ℝ)];ring
      _≤_:=mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le p1 (by linarith)) (by positivity [zero_le_one.trans c1])
  have low:(p:ℝ)^(6/7+4*t)/(p:ℝ)≤(p:ℝ)^(-1/7+6*t):=by
    rw [show (p:ℝ)^(6/7+4*t)/p=(p:ℝ)^(6/7+4*t-1) by rw [rpow_sub pp,rpow_one]]
    exact rpow_le_rpow_of_exponent_le p1 (by linarith)
  apply raw.trans
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add rad (xa.trans low)) (xb.trans low)) h0).trans_eq (by ring)
end YoungWu
end

-- OrbitGainOuter
section
open Real Finset
namespace YoungWu

theorem hurwitz_orbit_outer {t : ℝ} (tp : 0<t) :
    ∃D:ℝ,0≤D ∧ ∀(p N:ℕ) [Fact p.Prime], N ≤ 3*p →
      ∀ {α β η:ℝ}, HurwitzOrbitBand p t α β η →
      let R := ⌊1/(η*α)⌋₊
      let S := ⌊1/(η*β)⌋₊
      ‖hurwitzHeckeOuterSum p N R S α β η‖/((p:ℝ)+1)^2 ≤ D*(p:ℝ)^(-1/7+6*t) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (3/t)
  have grow := (div_lt_iff₀ tp).mp hj
  obtain ⟨D,d0,tail⟩ := hurwitz_hecke_completed_tail j
  refine ⟨D,d0,?_⟩
  intro p N _ np α β η h R S
  have pn := (Fact.out:p.Prime).pos
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr pn
  have po : 1 ≤ (p:ℝ) := by exact_mod_cast pn
  have ep := h.ep
  have ap := h.ap
  have bp := h.bp
  let T := η⁻¹
  have hp : 0 < T := inv_pos.mpr ep
  obtain ⟨pa,pb,_⟩ := h.common
  have bound : D*(p:ℝ)^2/(η*T^j) ≤ D*(p:ℝ)^(-1/7+6*t) := by
    have ht : T = (p:ℝ)^t := by dsimp only [T]; rw [h.et, Real.rpow_neg pp.le, inv_inv]
    rw [ht,h.et,← rpow_mul_natCast pp.le,← rpow_add pp,mul_div_assoc,← rpow_two,← rpow_sub pp]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le po (by linarith)) d0
  apply le_trans _ bound
  apply tail p pn (range N) (fun i hi => (mem_range.mp hi).trans_le np)
    ap bp ep h.sm h.ab pa pb hp (fun i => hurwitzHeckeOuterModes (i+1) R S)
  intro i _ z hz
  have e := (mem_filter.mp hz).2
  change ¬(_≤R ∧ _≤S) at e
  have lift (m:ℤ) (a:ℝ) (a0:0<a) (big:⌊1/(η*a)⌋₊ < m.natAbs) : T≤a*|(m:ℝ)| := by
    rw [show 1/(η*a)=T/a by dsimp only [T];ring] at big
    have b := (Nat.lt_of_floor_lt big).le
    have eq : (m.natAbs:ℝ)=|(m:ℝ)| := by
      simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun t:ℤ=>(t:ℝ)) (Int.natCast_natAbs m)
    rw [eq] at b
    simpa only [mul_comm] using (div_le_iff₀ a0).mp b
  by_cases x : z.1.valMinAbs.natAbs ≤ R
  · exact Or.inr (lift _ _ bp (lt_of_not_ge (fun y=>e ⟨x,y⟩)))
  · exact Or.inl (lift _ _ ap (lt_of_not_ge x))

end YoungWu
end

-- OrbitGainRemainder
section
open Real Finset
namespace YoungWu

theorem hurwitz_orbit_variance_remainder {t : ℝ} (tp : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] {α β η : ℝ},
    HurwitzOrbitBand p t α β η →
    let N := ⌈(5/2:ℝ)*p⌉₊
    let R := ⌊1/(η*α)⌋₊
    let S := ⌊1/(η*β)⌋₊
    hurwitzHeckeFrameVariance p α β η ≤ (hurwitzHeckeCentralBulk p N R S α β η).re/((p:ℝ)+1)^2 +
      C*(p:ℝ)^(-1/7+6*t) := by
  obtain ⟨D,d0,tail⟩ := hurwitz_orbit_outer tp
  obtain ⟨V,v0,vert⟩ := hurwitz_hecke_true_singular_axis
  obtain ⟨K,k0,cap⟩ := hurwitz_overlap_height
  obtain ⟨A,a0,axes⟩ := hurwitz_orbit_axes tp
  obtain ⟨Z,z0,zero⟩ := hurwitz_orbit_zero tp
  refine ⟨D+V+K+A+Z, by positivity, ?_⟩
  intro p _ α β η h N R S
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have po : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out:p.Prime).one_le
  have nr : (5/2:ℝ)*p ≤ (N:ℝ) := Nat.le_ceil _
  have nn : N ≤ 3*p := Nat.ceil_le.mpr (by push_cast; linarith)
  have pn : 2*p ≤ N := by exact_mod_cast (show 2*(p:ℝ)≤N by linarith)
  have ep := h.ep
  have ap := h.ap
  have bp := h.bp
  have ab := h.ab
  have eh := h.sm
  have eqn := hurwitz_hecke_variance_frequency_identity p N R S (by omega) ap bp ep
    (by linarith [h.a]) (by linarith [h.b]) (by linarith) ab
  have outer := tail p N nn h
  have axis := axes p h
  have z := zero p h
  let E := (p:ℝ)^(-1/7+6*t)
  change ‖hurwitzHeckeOuterSum p N R S α β η‖/_ ≤ D*E at outer
  change ‖hurwitzHeckeCentralAxis p N R S α β η‖/((p:ℝ)+1)^2 ≤ A*E at axis
  change ‖hurwitzActualZeroMode p N α β η-1‖ ≤ Z*E at z
  have low : (p:ℝ)^(6/7+4*t)/(p:ℝ) ≤ E := by
    rw [show (p:ℝ)^(6/7+4*t)/p=(p:ℝ)^(6/7+4*t-1) by rw [rpow_sub pp,rpow_one]]
    exact rpow_le_rpow_of_exponent_le po (by linarith)
  obtain ⟨_,_,_,_,_,_,_,_,_,dg,ve,_⟩ := h.common
  have v := vert p ap bp ep (by linarith) ab
  change ‖hurwitzHeckeVertical p α β η‖/_ ≤ _ at v
  rw [show V/(p*α*η)=V*(1/(p*α*η)) by ring] at v
  have vc := v.trans (mul_le_mul_of_nonneg_left (ve.trans low) v0)
  have dc : hurwitzRealOverlap α β η 1/((p:ℝ)+1) ≤ K*E := by
    have kk : hurwitzRealOverlap α β η 1 ≤ K/(α*β*η) :=
      (Complex.re_le_norm (hurwitzRealOverlap α β η 1:ℂ)).trans (cap ap bp ep (by linarith) ab 1)
    calc
      _ ≤ (K/(α*β*η))/((p:ℝ)+1) := by gcongr
      _ ≤ (K/(α*β*η))/(p:ℝ) := by gcongr;linarith
      _ = K*(1/(p*α*β*η)) := by ring
      _ ≤ K*E := mul_le_mul_of_nonneg_left (dg.trans low) k0
  rw [eqn,add_div,add_div,add_div]
  have le (x:ℂ) : x.re/((p:ℝ)+1)^2 ≤ ‖x‖/((p:ℝ)+1)^2 := by gcongr;exact Complex.re_le_norm _
  calc
    _ ≤ K*E + Z*E + (A*E + (hurwitzHeckeCentralBulk p N R S α β η).re/((p:ℝ)+1)^2 +
        D*E + V*E) := add_le_add (add_le_add dc ((Complex.re_le_norm _).trans z))
        (add_le_add (add_le_add (add_le_add ((le _).trans axis) le_rfl)
          ((le _).trans outer)) ((le _).trans vc))
    _ = _ := by dsimp only [E];ring

end YoungWu
end

-- OrbitGainVariance
section
open Real
namespace YoungWu

theorem hurwitz_orbit_variance {t d : ℝ} (tp : 0 < t) (ht : t ≤ 1/2000)
    (dl : 5/14 ≤ d) (dh : d ≤ 3/7) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] {K U : ℝ},
    0 < K → 0 < U → K ≤ √(p:ℝ) → U ≤ √(p:ℝ) → (p:ℝ)^(1-d) ≤ K*U →
    let η := (p:ℝ)^(-t)
    η ≤ 1/136 → hurwitzHeckeFrameVariance p (η*K^2/p) (η*U^2/p) η ≤ C*(p:ℝ)^(d-1/2+17*t) := by
  obtain ⟨A,a0,central⟩ := hurwitz_orbit_central tp dh
  obtain ⟨B,b0,rest⟩ := hurwitz_orbit_variance_remainder tp
  refine ⟨A+B,by positivity,?_⟩
  intro p _ K U kp up kh uh ku η sm
  have pn := (Fact.out:p.Prime).pos
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr pn
  have po : 1 ≤ (p:ℝ) := by exact_mod_cast pn
  have wide : (p:ℝ)^(4/7:ℝ) ≤ K*U :=
    (rpow_le_rpow_of_exponent_le po (show 4/7 ≤ 1-d by linarith)).trans ku
  have h := hurwitz_orbit_band tp ht kp up kh uh wide sm
  have size := hurwitz_orbit_product_cutoff (t:=t) pp kp up ku
  have c := central p h size
  have s := rest p h
  have le (x:ℂ) : x.re/((p:ℝ)+1)^2 ≤ ‖x‖/((p:ℝ)+1)^2 := by gcongr;exact Complex.re_le_norm _
  have l := rpow_le_rpow_of_exponent_le po (show -1/7+6*t ≤ d-1/2+17*t by linarith)
  apply s.trans
  rw [add_mul]
  exact add_le_add ((le _).trans c) (mul_le_mul_of_nonneg_left l b0)

end YoungWu
end

-- AngleBudget
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided

open private polylog_loss from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices

theorem budget {t:ℝ} (tp:0< t):
    ∃ B:ℝ,0≤ B ∧ ∀{p N:ℕ}, 0< p → 0< N → N≤ p →
     (levels p:ℝ)^2 * tax p * (1+log N) ≤ B*(p:ℝ)^t:=by
  obtain ⟨B,bp,hb⟩:=polylog_loss 4 tp
  have l2:=log_pos (show (1:ℝ)<2 by norm_num)
  refine ⟨(1+1/log 2)^2*4^2*5*B,by positivity,?_⟩
  intro p N pp np nu
  have p1 : (1:ℝ)≤ p:=by exact_mod_cast pp
  have n1 : (1:ℝ)≤ N:=by exact_mod_cast np
  have lp:=log_nonneg p1
  have ln:=log_nonneg n1
  have t0:=zero_le_one.trans (tax_one p)
  have lv : (levels p:ℝ)≤(1+1/log 2)*4*(1+log p):=by
    refine (log_levels (show 0< p^4 by positivity)).trans ?_
    rw [Nat.cast_pow,log_pow,mul_assoc]
    norm_num
    gcongr
    linarith
  have tv : tax p ≤ 5*(1+log p):=by
    have a : ((2*p+1:ℕ):ℝ)≤3*(p:ℝ):=by push_cast;linarith
    have b:=log_le_log (by positivity) a
    rw [log_mul (by norm_num) (by positivity)] at b
    unfold tax
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)]
  calc
    _ ≤ ((1+1/log 2)*4*(1+log p))^2 * (5*(1+log p)) * (1+log p):=by
      gcongr
    _ = (1+1/log 2)^2*4^2*5*(1+log p)^4:=by ring
    _ ≤ _:=by rw [mul_assoc _ B];gcongr;exact hb p1

end YoungWu.Angle
end

-- AngleGeometry
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open scoped SchwartzMap FourierTransform

noncomputable def geometry (p n K:ℕ) (B:ℝ→ℂ) (c:ℕ):ℂ:=
  Divided.kl c n (p^2:ℕ) * ((2*π/(c:ℝ):ℝ):ℂ) * B (ray n (p^2) c/K)

noncomputable def residue (p n K:ℕ) (B:ℝ→ℂ) (c:ℕ):ℂ:=
  geometry p n K B c -
    ∑ w∈Icc (2*K) (4*K),coef B K w * term w n (p^2) c

variable {K p n:ℕ} {B:𝓢(ℝ, ℂ)}

end YoungWu.Angle
end

-- AngleTransform
section
open MeasureTheory
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu.Angle
open YoungWu.Divided
open scoped SchwartzMap FourierTransform

noncomputable def lengthScale (p K v:ℕ):ℝ:=4*π*(p:ℝ)/v/K

noncomputable def curveW (L:ℝ) (B ψ:ℝ→ℂ) (y:ℝ):ℂ:=
  ∫ z:ℝ, Complex.exp ((2*π*((z/L)^2)*y:ℝ)*Complex.I)*B z*ψ ((z/L)^2)

noncomputable def inversePhase (p v:ℕ) (u:ℤ):ℂ:=
  if hv:v=0 then 0 else
    letI : NeZero v:=⟨hv⟩
    invZ v (p^2:ℕ) u

noncomputable def model (p K:ℕ) (B ψ:ℝ→ℂ) (v:ℕ) (u:ℤ):ℂ:=
  inversePhase p v u * curveW (lengthScale p K v) B ψ ((u:ℝ)/v)

noncomputable def factor (p K n:ℕ) (ψ:ℝ→ℂ):ℂ:=
  (((p:ℝ)/K/sqrt n:ℝ):ℂ)*ψ n

def Short (N:ℕ) (ψ:ℝ→ℂ):Prop:=
  ∀n:ℕ,N< n→ψ n=0

variable {K p v N:ℕ} {B ψ:𝓢(ℝ, ℂ)}

theorem geometry_profile (p K n v:ℕ) (B ψ:ℝ→ℂ):
    kl v n (p^2:ℕ) * profile (lengthScale p K v) B ψ n =
      factor p K n ψ * geometry p n K B v:=by
  rw [factor,geometry,ray_square,profile,lengthScale,
    show 4*π*(p:ℝ)/v/K*sqrt n=4*π*p*sqrt n/v/K by ring]
  push_cast;ring

theorem model_sum (pp:0< p) (kp:0< K) (ib:Inside B) (sh:Short N ψ) (v:ℕ):
    HasSum (model p K B ψ v) (∑n∈Icc 1 N, factor p K n ψ * geometry p n K B v):=by
  by_cases vv:v=0
  · have z:model p K B ψ 0=(fun _=>0):=by funext; simp [model,inversePhase]
    simp [vv,z,geometry]
  let _ : NeZero v:=⟨vv⟩
  have lp:0< lengthScale p K v:=by unfold lengthScale;positivity
  obtain ⟨g,hg⟩:=profile_schwartz lp ib ψ
  have h:=poisson v (p^2:ℕ) g (scaled_support hg)
  have u: (∑' n:ℕ, kl v n (p^2:ℕ)*g n)=∑n∈Icc 1 N, factor p K n ψ * geometry p n K B v:=by
    rw [tsum_eq_sum (s:=Icc 1 N)]
    · exact sum_congr rfl fun n _=> by rw [hg,geometry_profile]
    intro n hn
    by_cases z:n=0
    · rw [z,Nat.cast_zero,scaled_support hg 0 le_rfl,mul_zero]
    have t:N< n:=by simp only [mem_Icc] at hn;omega
    rw [hg,profile,sh n t,mul_zero,mul_zero]
  rw [u] at h
  refine h.congr_fun ?_
  intro i
  rw [model,inversePhase,dite_eq_right vv,scaled_inv lp ib hg]
  rfl

end YoungWu.Angle
end

-- AngleHeatInput
section
open MeasureTheory Real Filter
open scoped Topology SchwartzMap ComplexConjugate

namespace YoungWu.Angle.Heat

variable {p K : ℕ} {B : 𝓢(ℝ, ℂ)} {L η : ℝ}

noncomputable def thermal (η x : ℝ) : ℂ := (Real.exp (-(2 * π * η * x)) : ℂ)

open Asymptotics Topology

end YoungWu.Angle.Heat
end

-- AngleHeatWeight
section
open MeasureTheory Real Filter Finset
open scoped Topology SchwartzMap

namespace YoungWu.Angle.Heat

noncomputable def thermalPet (p w : ℕ) (η : ℝ) : ℂ :=
  ∑' n : ℕ, thermal η n / (sqrt n : ℂ) * pet w n (p ^ 2)

noncomputable def reflected (p K : ℕ) (B : ℝ → ℂ) (η : ℝ) : ℝ :=
  (∑ w ∈ Icc (2 * K) (4 * K),
    (-1 : ℂ) ^ w * K * B (degree w / K) * thermalPet p w η).re

variable {w p K : ℕ} {η : ℝ}

end YoungWu.Angle.Heat
end

-- AngleHeatMellin
section
open MeasureTheory Filter
open UpperHalfPlane hiding I
open Erdos287.HolomorphicSieve Erdos287.HolomorphicPoincare
open scoped Real Topology

namespace YoungWu.Angle.Heat

variable {w m n : ℕ} {η t : ℝ}

theorem cusp_const {k : ℕ} (f : Forms 1 k) :
    qCoefficient f 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero f zero_lt_one (one_mem_strictPeriods 1)

end YoungWu.Angle.Heat
end

-- AngleHeatPoincare
section
open MeasureTheory Filter
open UpperHalfPlane hiding I
open Erdos287.HolomorphicSieve Erdos287.HolomorphicPoincare
open scoped Real Topology

namespace YoungWu.Angle.Heat

variable {w m n : ℕ} {η t : ℝ}

noncomputable def traceScale (w m : ℕ) : ℝ :=
  (m : ℝ) ^ (((2 * w - 1 : ℕ) : ℝ) / 2)

theorem traceScale_sq (p : ℕ) (pp : 0 < p) :
    traceScale w (p ^ 2) = (p : ℝ) ^ (2*w-1) := by
  rw [traceScale, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)]
  push_cast
  rw [show 2 * (((2*w-1:ℕ):ℝ)/2) = ((2*w-1:ℕ):ℝ) by ring, Real.rpow_natCast]

end YoungWu.Angle.Heat
end

-- AngleHeatFinite
section
open MeasureTheory Filter
open UpperHalfPlane hiding I
open Erdos287.HolomorphicSieve Erdos287.HolomorphicPoincare
open scoped Real Topology

namespace YoungWu.Angle.Heat

variable {w m n : ℕ} {η t : ℝ}

open scoped MatrixGroups

theorem level_one_group :
    (CongruenceSubgroup.Gamma0 1 : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
  have e : CongruenceSubgroup.Gamma0 1 = CongruenceSubgroup.Gamma 1 := by
    ext g
    simp only [CongruenceSubgroup.Gamma_one_top, Subgroup.mem_top,
      CongruenceSubgroup.Gamma0_mem, iff_true]
    exact Subsingleton.elim ..
  rw [e, CongruenceSubgroup.Gamma_one_coe_eq_SL]

theorem forms_finite (k : ℕ) : FiniteDimensional ℂ (Forms 1 k) := by
  have h (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] (e : Γ = 𝒮ℒ) :
      FiniteDimensional ℂ (CuspForm Γ k) := by
    subst Γ
    exact FiniteDimensional.of_injective CuspForm.toModularFormₗ
      CuspForm.toModularFormₗ_injective
  exact h _ level_one_group

theorem fourierBasis_finite {k : ℕ} (B : NativeSpectralBasis 1 k) : Finite B.index := by
  let := forms_finite k
  have h : LinearIndependent ℂ B.forms :=
    LinearIndependent.of_comp (peterssonLinear (N := 1) (k := k)) B.orthonormal.linearIndependent
  exact h.finite

noncomputable abbrev fourierBasisFintype {k : ℕ} (B : NativeSpectralBasis 1 k) : Fintype B.index :=
  letI := fourierBasis_finite B
  Fintype.ofFinite B.index

end YoungWu.Angle.Heat
end

-- AngleHeatSpectral
section
open MeasureTheory Filter
open UpperHalfPlane hiding I
open Erdos287.HolomorphicSieve Erdos287.HolomorphicPoincare
open scoped Real Topology

namespace YoungWu.Angle.Heat

variable {w m n : ℕ} {η t : ℝ}

open scoped ComplexConjugate
open Finset

variable {y : ℝ}

noncomputable def spectralScale (w : ℕ) : ℝ :=
  (4 * π) ^ (((2*w-1:ℕ) : ℝ) / 2)

end YoungWu.Angle.Heat
end

-- AngleHeatCoordinates
section
open Erdos287.HolomorphicSieve Erdos287.HolomorphicPoincare
open scoped InnerProductSpace ComplexConjugate Real
open Finset

namespace YoungWu.Angle.Heat.Hecke

variable {w a b n p : ℕ}

variable (B : NativeSpectralBasis 1 (2*w)) [Fintype B.index]

noncomputable def column (n : ℕ) : EuclideanSpace ℂ B.index :=
  WithLp.toLp 2 fun i => spectralCoefficient (B.forms i) n

noncomputable def form (x : EuclideanSpace ℂ B.index) : Forms 1 (2*w) :=
  ∑ i, conj (x i) • B.forms i

omit [Fintype B.index] in
theorem column_apply (n : ℕ) (i : B.index) :
    column B n i = spectralCoefficient (B.forms i) n := rfl

omit [Fintype B.index] in
theorem column_zero : column B 0 = 0 := by
  ext i
  simp [column_apply, spectralCoefficient, cusp_const]

theorem qCoefficient_zero {k : ℕ} (n : ℕ) : qCoefficient (0 : Forms 1 k) n = 0 := by
  simpa using qCoefficient_smul 0 (0 : Forms 1 k) n

theorem qCoefficient_sum {k : ℕ} {ι : Type*} (f : ι → Forms 1 k) (S : Finset ι) (n : ℕ) :
    qCoefficient (∑ i ∈ S, f i) n = ∑ i ∈ S, qCoefficient (f i) n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [qCoefficient_zero]
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi, qCoefficient_add, ih]

theorem form_coeff (x : EuclideanSpace ℂ B.index) (n : ℕ) :
    spectralCoefficient (form B x) n = ⟪x, column B n⟫_ℂ := by
  rw [spectralCoefficient, form, qCoefficient_sum, sum_div, PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  rw [qCoefficient_smul, column_apply, RCLike.inner_apply, spectralCoefficient]
  ring

theorem form_eq_zero {k : ℕ} {f : Forms 1 k}
    (h : ∀ n : ℕ, qCoefficient f n = 0) : f = 0 := by
  ext z
  have hs := ModularForm.hasSum_qExpansion f zero_lt_one (one_mem_strictPeriods 1) z
  rw [← hs.tsum_eq]
  have hg (n : ℕ) : (UpperHalfPlane.qExpansion 1 f).coeff n = 0 := h n
  simp [hg]

theorem spectral_eq_zero {k : ℕ} {f : Forms 1 k}
    (h : ∀ n : ℕ, spectralCoefficient f n = 0) : f = 0 := by
  apply form_eq_zero
  intro n
  rcases n.eq_zero_or_pos with rfl | np
  · exact cusp_const f
  have hn := h n
  rw [spectralCoefficient, div_eq_zero_iff] at hn
  apply hn.resolve_right
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'

theorem form_injective_zero {x : EuclideanSpace ℂ B.index} (h : form B x = 0) : x = 0 := by
  have hi : LinearIndependent ℂ B.forms :=
    LinearIndependent.of_comp (peterssonLinear (N := 1) (k := 2*w)) B.orthonormal.linearIndependent
  ext i
  have he := Fintype.linearIndependent_iff.mp hi (fun j => conj (x j)) h i
  simpa using he

theorem column_span : Submodule.span ℂ (Set.range (column B)) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro x hx
  apply form_injective_zero B
  apply spectral_eq_zero
  intro n
  rw [form_coeff]
  exact Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span
    (Set.mem_range_self n)) hx

theorem pet_inner (wp : 0 < w) (ap : 0 < a) (bp : 0 < b) :
    pet w a b = ((2*w-2).factorial : ℂ) * ⟪column B b, column B a⟫_ℂ := by
  rw [← (pet_hasSum B wp ap bp).tsum_eq, tsum_fintype, PiLp.inner_apply, mul_sum]
  exact sum_congr rfl fun i _ => by rw [RCLike.inner_apply, column_apply, column_apply]

end YoungWu.Angle.Heat.Hecke
end

-- AngleHeatEigen
section
open Erdos287.HolomorphicSieve Erdos287.HolomorphicPoincare
open scoped InnerProductSpace ComplexConjugate Real
open Finset

namespace YoungWu.Angle.Heat.Hecke

variable {w a b n p : ℕ}

variable (B : NativeSpectralBasis 1 (2*w)) [Fintype B.index]

theorem column_symmetric (hw : 2 ≤ w) (p : ℕ) (hp : p.Prime) (a b : ℕ) :
    ⟪swing (column B) p a, column B b⟫_ℂ = ⟪column B a, swing (column B) p b⟫_ℂ := by
  rcases a.eq_zero_or_pos with rfl | ha
  · simp [swing, column_zero]
  rcases b.eq_zero_or_pos with rfl | hb
  · simp [swing, column_zero]
  have wp : 0 < w := by omega
  have nn : ((2*w-2).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  apply mul_left_cancel₀ nn
  rw [swing, swing, inner_add_left, inner_add_right, mul_add, mul_add,
    ← pet_inner B wp hb (mul_pos hp.pos ha), ← pet_inner B wp (mul_pos hp.pos hb) ha]
  have la : ((2*w-2).factorial : ℂ) *
      ⟪if p ∣ a then column B (a/p) else 0, column B b⟫_ℂ =
      if p ∣ a then pet w b (a/p) else 0 := by
    split
    · rename_i pa; exact (pet_inner B wp hb (Nat.div_pos (Nat.le_of_dvd ha pa) hp.pos)).symm
    · simp
  have lb : ((2*w-2).factorial : ℂ) *
      ⟪column B a, if p ∣ b then column B (b/p) else 0⟫_ℂ =
      if p ∣ b then pet w (b/p) a else 0 := by
    split
    · rename_i pb; exact (pet_inner B wp (Nat.div_pos (Nat.le_of_dvd hb pb) hp.pos) ha).symm
    · simp
  rw [la, lb]
  exact (pet_shift hw hp hb ha).symm

structure EigenRow (x : EuclideanSpace ℂ B.index) (l : ℕ → ℝ) : Prop where
  arith : IsHecke l
  nz : ⟪x, column B 1⟫_ℂ ≠ 0
  coeff : ∀ n, ⟪x, column B n⟫_ℂ = (l n : ℂ) * ⟪x, column B 1⟫_ℂ

theorem hecke_basis (hw : 2 ≤ w) :
    ∃ J : Type, ∃ _ : Fintype J, ∃ b : OrthonormalBasis J ℂ (EuclideanSpace ℂ B.index),
      ∃ l : J → ℕ → ℝ, ∀ j, EigenRow B (b j) (l j) := by
  obtain ⟨J, fj, b, μ, h⟩ := prime_basis (column_span B) (column_symmetric B hw)
  have e (j : J) : ∃ l, EigenRow B (b j) l := by
    obtain ⟨nz, l, hl, c⟩ := eigen_row (column_span B) (column_zero B)
      (b.orthonormal.ne_zero j) (μ j) (h j)
    exact ⟨l, hl, nz, c⟩
  choose l hl using e
  exact ⟨J, fj, b, l, hl⟩

noncomputable def mass (x : EuclideanSpace ℂ B.index) : ℝ :=
  ((2*w-2).factorial : ℝ) * ‖⟪x, column B 1⟫_ℂ‖ ^ 2

theorem mass_pos {x : EuclideanSpace ℂ B.index} {l : ℕ → ℝ} (hx : EigenRow B x l) :
    0 < mass B x := by
  rw [mass]
  exact mul_pos (by positivity) (pow_pos (norm_pos_iff.mpr hx.nz) _)

theorem pet_gram {J : Type} [Fintype J] (b : OrthonormalBasis J ℂ (EuclideanSpace ℂ B.index))
    (l : J → ℕ → ℝ) (h : ∀ j, EigenRow B (b j) (l j)) (wp : 0 < w)
    {m n : ℕ} (mp : 0 < m) (np : 0 < n) :
    pet w m n = ((∑ j, mass B (b j) * l j m * l j n : ℝ) : ℂ) := by
  rw [pet_inner B wp mp np, ← b.sum_inner_mul_inner, mul_sum, Complex.ofReal_sum]
  apply sum_congr rfl
  intro j _
  rw [← inner_conj_symm (column B n) (b j), (h j).coeff n, (h j).coeff m, mass,
    map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow, ← Complex.mul_conj']
  ring

end YoungWu.Angle.Heat.Hecke
end

-- AngleHeatNormalized
section
open Erdos287.HolomorphicSieve Erdos287.HolomorphicPoincare
open scoped InnerProductSpace ComplexConjugate Real
open Finset

namespace YoungWu.Angle.Heat.Hecke

variable {w a b n p : ℕ}

theorem traceScale_one (w : ℕ) : traceScale w 1 = 1 := by
  simp [traceScale]

theorem spectralScale_pos (w : ℕ) : 0 < spectralScale w := by
  unfold spectralScale
  positivity

theorem qCoefficient_scale (f : Forms 1 (2*w)) (n : ℕ) :
    qCoefficient f n = spectralCoefficient f n * (spectralScale w : ℂ) * traceScale w n := by
  rcases n.eq_zero_or_pos with rfl | np
  · simp [spectralCoefficient, cusp_const]
  rw [spectralCoefficient, spectralScale, traceScale,
    Real.mul_rpow (by positivity : 0 ≤ 4 * π) (by positivity),
    Complex.ofReal_mul, mul_assoc]
  exact (div_mul_cancel₀ _ (by
    rw [← Complex.ofReal_mul]
    exact Complex.ofReal_ne_zero.mpr (by positivity))).symm

variable (B : NativeSpectralBasis 1 (2*w)) [Fintype B.index]
variable {x : EuclideanSpace ℂ B.index} {l : ℕ → ℝ}

noncomputable def normalized (x : EuclideanSpace ℂ B.index) : Forms 1 (2*w) :=
  (qCoefficient (form B x) 1)⁻¹ • form B x

theorem form_first (x : EuclideanSpace ℂ B.index) :
    qCoefficient (form B x) 1 = ⟪x, column B 1⟫_ℂ * spectralScale w := by
  rw [qCoefficient_scale, form_coeff, traceScale_one, Complex.ofReal_one, mul_one]

theorem form_first_ne (hx : EigenRow B x l) : qCoefficient (form B x) 1 ≠ 0 := by
  rw [form_first]
  exact mul_ne_zero hx.nz (Complex.ofReal_ne_zero.mpr (spectralScale_pos _).ne')

theorem normalized_coeff (hx : EigenRow B x l) (n : ℕ) :
    qCoefficient (normalized B x) n = ((traceScale w n * l n : ℝ) : ℂ) := by
  rw [normalized, qCoefficient_smul, ← div_eq_inv_mul, div_eq_iff (form_first_ne B hx), form_first,
    qCoefficient_scale, form_coeff, hx.coeff n, Complex.ofReal_mul]
  ring

end YoungWu.Angle.Heat.Hecke
end

-- AngleHeatFamily
section
open Erdos287.HolomorphicSieve Erdos287.HolomorphicPoincare
open scoped InnerProductSpace ComplexConjugate Real
open Finset

namespace YoungWu.Angle.Heat.Hecke

variable {w a b n p : ℕ}

structure Family (w : ℕ) where
  index : Type
  [finite : Fintype index]
  forms : index → Forms 1 (2*w)
  lam : index → ℕ → ℝ
  omega : index → ℝ
  weight_ge : 2 ≤ w
  positive : ∀ i, 0 < omega i
  arithmetic : ∀ i, IsHecke (lam i)
  fourier : ∀ i n, qCoefficient (forms i) n = ((traceScale w n * lam i n : ℝ) : ℂ)
  trace : ∀ {a b : ℕ}, 0 < a → 0 < b →
    pet w a b = ((∑ i, omega i * lam i a * lam i b : ℝ) : ℂ)

instance familyFintype (H : Family w) : Fintype H.index := H.finite

theorem system_of_basis (B : NativeSpectralBasis 1 (2*w)) (hw : 2 ≤ w) :
    Nonempty (Family w) := by
  let := fourierBasisFintype B
  obtain ⟨J, fj, b, l, h⟩ := hecke_basis B hw
  exact ⟨{
    index := J
    finite := fj
    forms := fun j => normalized B (b j)
    lam := l
    omega := fun j => mass B (b j)
    weight_ge := hw
    positive := fun j => mass_pos B (h j)
    arithmetic := fun j => (h j).arith
    fourier := fun j => normalized_coeff B (h j)
    trace := fun ha hb => pet_gram B b l h (by omega) ha hb }⟩

theorem system (hw : 2 ≤ w) : Nonempty (Family w) :=
  system_of_basis (nAtiveSpectralBasis 1 (2*w)) hw

noncomputable def family (hw : 2 ≤ w) : Family w :=
  Classical.choice (system hw)

variable (H : Family w)

theorem lam_one (i : H.index) : H.lam i 1 = 1 :=
  (H.arithmetic i).one

theorem lam_prime (i : H.index) (hp : p.Prime) (an : 0 < n) :
    H.lam i (p*n) + (if p ∣ n then H.lam i (n/p) else 0) = H.lam i p * H.lam i n :=
  (H.arithmetic i).step hp an

theorem lam_coprime (i : H.index) (ha : 0 < a) (hb : 0 < b) (ab : a.Coprime b) :
    H.lam i (a*b) = H.lam i a * H.lam i b :=
  eigen_coprime _ (lam_one H i) (H.arithmetic i).step ha hb ab

theorem q_one (i : H.index) : qCoefficient (H.forms i) 1 = 1 := by
  rw [H.fourier, traceScale_one, lam_one, mul_one, Complex.ofReal_one]

end YoungWu.Angle.Heat.Hecke
end

-- AngleHeatHecke
section
open Erdos287.HolomorphicSieve Erdos287.HolomorphicPoincare
open scoped InnerProductSpace ComplexConjugate Real
open Finset

namespace YoungWu.Angle.Heat.Hecke

variable {w a b n p : ℕ}

open scoped SchwartzMap

variable (H : Family w)

theorem trace_real (ha : 0 < a) (hb : 0 < b) :
    (pet w a b).re = ∑ i, H.omega i * H.lam i a * H.lam i b := by
  rw [H.trace ha hb, Complex.ofReal_re]

variable {K : ℕ}

end YoungWu.Angle.Heat.Hecke
end

-- AngleHeatUniform
section
open Finset Real

namespace YoungWu.Angle.Heat.Hecke

variable {w m n d p K N : ℕ}

open Filter Asymptotics Erdos287.HolomorphicSieve

variable (H : Family w) (i : H.index)

theorem harmonic_sum (N : ℕ) :
    (∑ d ∈ Icc 1 N, (d : ℝ)⁻¹) ≤ 1 + Real.log N := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    using harmonic_le_one_add_log N

end YoungWu.Angle.Heat.Hecke
end
