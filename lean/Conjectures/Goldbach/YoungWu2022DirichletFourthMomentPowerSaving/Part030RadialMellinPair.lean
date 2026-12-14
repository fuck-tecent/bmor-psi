import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part027SameVariableBoxes
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.NumberTheory.AbelSummation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

-- RadialMellinPair
section
open Complex Real MeasureTheory Set Filter
open scoped FourierTransform Topology
namespace YoungWu
open private rexp_neg_image_aux rexp_neg_deriv_aux rexp_neg_injOn_aux rexp_cexp_aux from Mathlib.Analysis.MellinInversion

set_option maxHeartbeats 1400000 in
private theorem mellin_from_inverse {f : ℝ→ℂ} {F : ℂ→ℂ} (x : ℝ)
    (hf : MellinConvergent f (x:ℂ)) (hF : Integrable (fun t=>F (vertical x t)))
    (hc : Continuous (fun t=>F (vertical x t))) (eq : ∀y : ℝ,0<y → mellinInv x F y=f y) (t : ℝ) :
    mellin f (vertical x t)=F (vertical x t) := by
  let g (u:ℝ):=Real.exp (-x*u) • f (Real.exp (-u))
  let k (v:ℝ):=F (vertical x ((2*Real.pi)*v))
  have pp : 2*Real.pi≠0 := by positivity
  have gi : Integrable g := by
    rw [MellinConvergent,←rexp_neg_image_aux,integrableOn_image_iff_integrableOn_abs_deriv_smul
      MeasurableSet.univ rexp_neg_deriv_aux rexp_neg_injOn_aux] at hf
    simp only [integrableOn_univ,abs_neg,abs_of_pos (Real.exp_pos _),Function.comp_apply] at hf
    apply hf.congr <| Filter.Eventually.of_forall (fun y => ?_)
    change Real.exp (-y) • ((Real.exp (-y):ℂ)^((x:ℂ)-1) • f (Real.exp (-y)))=Real.exp (-x*y) • f (Real.exp (-y))
    rw [Complex.ofReal_exp,Complex.ofReal_neg,rexp_cexp_aux]
    norm_cast
  have gi' : 𝓕⁻ k=g := by
    funext u
    have ee:=eq (Real.exp (-u)) (Real.exp_pos _)
    rw [mellinInv_eq_fourierInv x F (Real.exp_pos _),Real.log_exp,neg_neg] at ee
    change _ • 𝓕⁻ (fun y:ℝ => F ((x:ℂ)+2*(Real.pi:ℂ)*(y:ℂ)*I)) u=_ at ee
    have kdef : (fun y:ℝ => F ((x:ℂ)+2*(Real.pi:ℂ)*(y:ℂ)*I))=k := by
      funext y;dsimp [k,vertical];push_cast;rfl
    rw [kdef] at ee
    change _=Real.exp (-x*u) • f (Real.exp (-u))
    rw [←ee,←Complex.coe_smul,smul_smul]
    have scalar : ((Real.exp (-x*u):ℝ):ℂ)*(Real.exp (-u):ℂ)^(-(x:ℂ))=1 := by
      rw [←Complex.ofReal_neg,←Complex.ofReal_cpow (Real.exp_pos _).le,←Complex.ofReal_mul,←Real.exp_mul,←Real.exp_add]
      push_cast;ring_nf;simp
    rw [smul_eq_mul,scalar,one_mul]
  have ki : Integrable k := hF.comp_mul_left' pp
  have kc : Continuous k := hc.comp (continuous_const.mul continuous_id)
  have kfi : Integrable (𝓕 k) := by
    have inv:=gi'.symm ▸ gi
    exact inv.comp_neg.congr (Filter.Eventually.of_forall (fun y=> by simp [fourierInv_eq_fourier_neg]))
  have inv:=kc.fourier_fourierInv_eq ki kfi
  rw [mellin_eq_fourier,vertical_re,vertical_im]
  change 𝓕 g (t/(2*Real.pi))=_
  rw [←gi',inv]
  dsimp only [k]
  rw [mul_div_cancel₀ _ pp]

noncomputable def hurwitzRadialRemainder (κ : ℕ) (y : ℝ) :=
  hurwitzRadialIntegral κ y-(hurwitzRadialConstant κ-(Real.log y:ℂ))

private theorem remainder_cont (κ : ℕ) : ContinuousOn (hurwitzRadialRemainder κ) (Ioi 0) := by
  obtain ⟨_,_,a⟩:=hurwitz_radial_near_derivative κ (by norm_num : (0:ℝ)<1/4) (by norm_num)
  intro y hy
  exact ((a hy).1.continuousAt.sub (continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.comp
    (Real.continuousAt_log hy.ne')))).continuousWithinAt

private theorem remainder_convergent (κ : ℕ) {z : ℂ} (zn : z.re<0) (zl : -(1/2)<z.re) :
    MellinConvergent (hurwitzRadialRemainder κ) z := by
  let a:=-z.re/2
  let b:=(1/2-z.re)/2
  have ao : 0<a := by dsimp [a];linarith
  have al : a<1/2 := by dsimp [a];linarith
  have bo : 0<b := by dsimp [b];linarith
  have bl : b<1/2 := by dsimp [b];linarith
  obtain ⟨C,_,ec⟩:=hurwitz_radial_near_derivative κ ao al
  obtain ⟨D,_,ed⟩:=hurwitz_radial_near_derivative κ bo bl
  apply mellinConvergent_of_isBigO_rpow (a:= -a) (b:= -b) ((remainder_cont κ).locallyIntegrableOn measurableSet_Ioi)
  · apply Asymptotics.IsBigO.of_bound C
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y yp
    simpa only [hurwitzRadialRemainder,neg_neg,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg yp.le a)] using (ec yp).2.1
  · dsimp [a];linarith
  · apply Asymptotics.IsBigO.of_bound D
    filter_upwards [self_mem_nhdsWithin] with y yp
    simpa only [hurwitzRadialRemainder,neg_neg,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg yp.le b)] using (ed yp).2.1
  · dsimp [b];linarith

private theorem line_inverse (κ:ℕ) (x y:ℝ) :
    mellinInv x (hurwitzRadialKernel κ 1) y=hurwitzRadialLine κ x y := by
  rw [mellinInv,hurwitzRadialLine,←Complex.coe_smul,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_mul,Complex.ofReal_ofNat,one_div]
  apply congrArg (fun z:ℂ=>(2*(Real.pi:ℂ))⁻¹*z)
  apply integral_congr_ae
  exact .of_forall (fun t=>mul_comm ..)

theorem hurwitz_radial_remainder_mellin (κ : ℕ) {x : ℝ} (xp : 0<x) (xl : x<1/2) (t : ℝ) :
    mellin (hurwitzRadialRemainder κ) (vertical (-x) t)=hurwitzRadialKernel κ 1 (vertical (-x) t) := by
  have df (u : ℝ) : vertical (-x) u≠0 := fun e=>by have k:=congrArg Complex.re e;simp at k;linarith
  have vc : Continuous (vertical (-x)) := by unfold vertical;fun_prop
  have hc : Continuous (fun u=>hurwitzRadialKernel κ 1 (vertical (-x) u)) := by
    apply continuous_iff_continuousAt.mpr;intro u
    have an:=(hurwitz_radial_numerator_analytic (κ:=κ) (y:=1) (by norm_num) (z:=vertical (-x) u) (by simp;linarith)).continuousAt
    exact ((an.div (continuousAt_id.pow 2) (pow_ne_zero _ (df u))).comp vc.continuousAt).congr
      (Filter.Eventually.of_forall fun t=>hurwitz_radial_kernel_regular (df t))
  obtain ⟨C,_,h⟩:=hurwitz_radial_strip_bound κ xp xl
  have gauss : Integrable (fun t:ℝ=>Real.exp (-(1/2)*t^2)) := integrable_exp_neg_mul_sq (by norm_num)
  have hi : Integrable (fun u=>hurwitzRadialKernel κ 1 (vertical (-x) u)) := by
    apply (gauss.const_mul C).mono' hc.aestronglyMeasurable (.of_forall ?_)
    intro u;have dst : x≤‖vertical (-x) u‖:=by simpa only [vertical_re,abs_neg,abs_of_pos xp] using Complex.abs_re_le_norm (vertical (-x) u)
    simpa using h (y:=1) zero_lt_one (-x) u le_rfl (by linarith) dst
  obtain ⟨_,_,split⟩:=hurwitz_radial_integral_split κ xp xl
  apply mellin_from_inverse (-x) (remainder_convergent κ (by simp;linarith) (by simp;linarith)) hi hc _ t
  intro y yp
  rw [line_inverse,hurwitz_radial_line_integral]
  exact (split yp).1.symm

end YoungWu
end

-- OrbitGainRadial
section
open Real MeasureTheory Filter
open scoped ContDiff FourierTransform Topology
namespace YoungWu


private theorem kernel_moments (κ n : ℕ) :
    Integrable (fun t : ℝ => ‖t‖^n * ‖hurwitzRadialKernel κ 1 (vertical 1 ((2*Real.pi)*t))‖) := by
  let K (u : ℝ) := hurwitzRadialKernel κ 1 (vertical 1 u)
  have kc : Continuous K := by
    have vc : Continuous (vertical 1) := by unfold vertical; fun_prop
    have vn (t : ℝ) : vertical 1 t ≠ 0 := fun e => by simpa using congrArg Complex.re e
    apply continuous_iff_continuousAt.mpr; intro t
    have a := (hurwitz_radial_numerator_analytic (κ:=κ) (y:=1) (by norm_num)
      (z:=vertical 1 t) (by norm_num)).continuousAt
    exact ((a.div (continuousAt_id.pow 2) (pow_ne_zero _ (vn t))).comp vc.continuousAt).congr
      (Filter.Eventually.of_forall (fun u => hurwitz_radial_kernel_regular (vn u)))
  obtain ⟨C,cp,bd⟩ := hurwitz_radial_right_bound κ (A:=1) le_rfl
  have weight : Integrable (fun t : ℝ => ‖t‖^n * Real.exp (-(2*Real.pi)^2*t^2)) := by
    simpa only [Real.norm_eq_abs,Real.rpow_natCast,abs_mul,abs_pow,abs_of_pos (Real.exp_pos _)] using
      (integrable_rpow_mul_exp_neg_mul_sq (b:=(2*Real.pi)^2) (by positivity)
        (s:=(n:ℝ)) (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])).norm
  have c : Continuous (fun t : ℝ => ‖t‖^n * ‖K ((2*Real.pi)*t)‖) := by fun_prop
  apply (weight.const_mul C).mono' c.aestronglyMeasurable (.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have b := bd (y:=1) zero_lt_one 1 ((2*Real.pi)*t) le_rfl le_rfl
  rw [Real.one_rpow,mul_one,mul_pow,← neg_mul] at b
  exact (mul_le_mul_of_nonneg_left b (show 0≤‖t‖^n by positivity)).trans_eq (by ring)

theorem hurwitz_orbit_radial_smooth (κ : ℕ) {y : ℝ} (yp : 0 < y) :
    ContDiffAt ℝ ∞ (hurwitzRadialIntegral κ) y := by
  let k (t : ℝ) := hurwitzRadialKernel κ 1 (vertical 1 ((2*Real.pi)*t))
  have fk : ContDiff ℝ ∞ (𝓕 k) := Real.contDiff_fourier (fun n _ => kernel_moments κ n)
  have d : ContDiffAt ℝ ∞ (fun x : ℝ => (x:ℂ)⁻¹ * 𝓕 k (Real.log x)) y :=
    (Complex.ofRealCLM.contDiff.contDiffAt.inv (Complex.ofReal_ne_zero.mpr yp.ne')).mul
      (fk.contDiffAt.comp y (Real.contDiffAt_log.mpr yp.ne'))
  apply d.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds yp] with x xp
  rw [hurwitzRadialIntegral,←hurwitz_radial_line_integral,←line_inverse,
    mellinInv_eq_fourierInv 1 (hurwitzRadialKernel κ 1) xp]
  have kdef : (fun t : ℝ => hurwitzRadialKernel κ 1 ((1:ℂ)+2*(Real.pi:ℂ)*(t:ℂ)*Complex.I)) = k := by
    funext t; dsimp [k,vertical]; push_cast; rfl
  rw [Complex.ofReal_one,kdef,fourierInv_eq_fourier_neg,neg_neg,Complex.cpow_neg,
    Complex.cpow_one,smul_eq_mul]

theorem hurwitz_orbit_signed_smooth (s : Bool) {y : ℝ} (yp : 0 < y) :
    ContDiffAt ℝ ∞ (hurwitzNormalizedSignedProfile s) y := by
  have par (κ : ℕ) : ContDiffAt ℝ ∞ (hurwitzNormalizedParityProfile κ) y := by
    have d : ContDiffAt ℝ ∞ (fun x => (Real.sqrt x : ℂ)) y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp y (Real.contDiffAt_sqrt yp.ne')
    unfold hurwitzNormalizedParityProfile
    simp only [div_eq_mul_inv]
    exact (hurwitz_orbit_radial_smooth κ yp).mul (d.inv (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 yp).ne'))
  exact ((par 0).add (contDiffAt_const.mul (par 1))).div_const _

end YoungWu
end

-- RadialPhysicalPair
section
open Complex Real MeasureTheory Filter Set
open scoped Topology
namespace YoungWu


private theorem positive_line (κ:ℕ) {x y:ℝ} (xp : 0<x) (xl : x<1/2) (yp : 0<y) :
    hurwitzRadialIntegral κ y=hurwitzRadialLine κ x y := by
  obtain ⟨C,cp,h⟩:=hurwitz_radial_strip_bound κ xp xl
  let J (z:ℂ):=hurwitzRadialNumerator κ y z/z^2
  have nz {z:ℂ} (hz:x≤z.re) : z≠0 := fun e=>by rw [e] at hz;simp at hz;linarith
  have an {z:ℂ} (hz:x≤z.re) : AnalyticAt ℂ J z := (hurwitz_radial_numerator_analytic yp (by linarith)).div (analyticAt_id.pow 2) (pow_ne_zero _ (nz hz))
  have level (a:ℝ) (lo:x≤a) (hi:a≤1) (t:ℝ) : ‖J (vertical a t)‖≤C*y^(-a)*Real.exp (-(1/2)*t^2) := by
    rw [show J (vertical a t)=hurwitzRadialKernel κ y (vertical a t) from hurwitz_radial_kernel_regular (nz (by simpa only [vertical_re] using lo))]
    exact h yp a t (by linarith) hi (lo.trans (by simpa only [vertical_re] using Complex.re_le_norm (vertical a t)))
  have gi : Integrable (fun t:ℝ=>Real.exp (-(1/2)*t^2)) := integrable_exp_neg_mul_sq (by norm_num)
  have int (a:ℝ) (lo:x≤a) (hi:a≤1) : Integrable (fun t=>J (vertical a t)) := by
    have va : Continuous (vertical a) := by unfold vertical;fun_prop
    have cc : Continuous (fun t=>J (vertical a t)) := continuous_iff_continuousAt.mpr (fun t => (an (z:=vertical a t) (by simpa only [vertical_re] using lo)).continuousAt.comp va.continuousAt)
    exact (gi.const_mul _).mono' cc.aestronglyMeasurable (.of_forall (level a lo hi))
  have h1 : x≤1:=by linarith
  have upper (a:ℝ) (lo:x≤a) (hi:a≤1) : y^(-a) ≤ max (y^(-x)) (y^(-(1:ℝ))) := by
    by_cases yp' : 1≤y
    · exact (Real.rpow_le_rpow_of_exponent_le yp' (by linarith)).trans (le_max_left ..)
    · exact (Real.rpow_le_rpow_of_exponent_ge yp (le_of_not_ge yp') (by linarith)).trans (le_max_right ..)
  have shift:=mellin_regular_shift h1 J (fun _ hz _=>an hz) (int x le_rfl h1) (int 1 h1 le_rfl)
    (C*max (y^(-x)) (y^(-(1:ℝ)))) (fun a t lo hi _=>(level a lo hi t).trans (by gcongr;exact upper a lo hi))
  have at_line (a:ℝ) (lo:x≤a) (t:ℝ) : J (vertical a t)=hurwitzRadialKernel κ y (vertical a t) := hurwitz_radial_kernel_regular (nz (by simpa only [vertical_re] using lo))
  simp_rw [at_line 1 h1,at_line x le_rfl] at shift
  rw [hurwitzRadialIntegral,hurwitz_radial_line_integral,shift]

private theorem inverse_product {K:ℝ→ℂ} {r:ℝ→ℂ} (x:ℝ) (ki:Integrable K)
    (ri:MellinConvergent r (-(x:ℂ))) :
    (∫ y in Ioi (0:ℝ),(r y/(y:ℂ))*(∫ t:ℝ,K t*(y:ℂ)^(-vertical x t)))=
      ∫ t:ℝ,K t*mellin r (-vertical x t) := by
  let g (y:ℝ):=(y:ℂ)^(-(x:ℂ)-1)*r y
  let phase (y t:ℝ):=Complex.exp (-(t:ℂ)*(Real.log y:ℂ)*I)
  let F (y t:ℝ):=g y*K t*phase y t
  have ig : Integrable g (volume.restrict (Ioi 0)) := ri
  have mp : Measurable (Function.uncurry phase) := by dsimp [Function.uncurry,phase];fun_prop
  have ua (y t:ℝ) : ‖phase y t‖=1 := by simp [phase,Complex.norm_exp]
  have prod : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod volume) := by
    have h:=ig.mul_prod ki
    apply h.norm.mono' (h.aestronglyMeasurable.mul mp.aestronglyMeasurable) (.of_forall ?_)
    intro z
    change ‖g z.1*K z.2*phase z.1 z.2‖≤‖g z.1*K z.2‖
    rw [norm_mul,ua,mul_one]
  have combined (y t:ℝ) (yp:0<y) : (y:ℂ)^(-vertical x t-1)=(y:ℂ)^(-(x:ℂ)-1)*phase y t := by
    have ne:=Complex.ofReal_ne_zero.mpr yp.ne'
    rw [show -vertical x t-1=(-(x:ℂ)-1)+(-(t:ℂ)*I) by unfold vertical;ring,Complex.cpow_add _ _ ne]
    apply congrArg (fun z : ℂ=>(y:ℂ)^(-(x:ℂ)-1)*z)
    unfold phase
    rw [Complex.cpow_def_of_ne_zero ne,←Complex.ofReal_log yp.le]
    congr 1;ring
  have rhs (t:ℝ) : (∫ y in Ioi (0:ℝ),F y t)=K t*mellin r (-vertical x t) := by
    rw [mellin,←integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y yp=>?_ )
    rw [smul_eq_mul,combined _ _ yp];dsimp only [F,g];ring
  have lhs (y:ℝ) (yp:0<y) : (∫ t:ℝ,F y t)=r y/(y:ℂ)*(∫ t:ℝ,K t*(y:ℂ)^(-vertical x t)) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    refine .of_forall (fun t=>?_ )
    have ne:=Complex.ofReal_ne_zero.mpr yp.ne'
    have mulpow:=(combined y t yp).symm
    rw [show -vertical x t-1= -vertical x t+(-1) by ring,Complex.cpow_add _ _ ne,Complex.cpow_neg_one] at mulpow
    calc
      F y t=(r y*K t)*((y:ℂ)^(-(x:ℂ)-1)*phase y t) := by dsimp [F,g];ring
      _=_ := by rw [mulpow];ring
  calc
    _=∫ y in Ioi (0:ℝ),∫ t:ℝ,F y t := setIntegral_congr_fun measurableSet_Ioi (fun y yp=>(lhs y yp).symm)
    _=∫ t:ℝ,∫ y in Ioi (0:ℝ),F y t := integral_integral_swap prod
    _=_ := integral_congr_ae (.of_forall rhs)

theorem hurwitz_radial_physical_pair (κ:ℕ) {x:ℝ} (xp:0<x) (xl:x<1/2) :
    (2*(Real.pi:ℂ))⁻¹*(∫ t:ℝ,hurwitzRadialKernel κ 1 (vertical x t)*hurwitzRadialKernel κ 1 (-vertical x t))=
    ∫ y in Ioi (0:ℝ),hurwitzRadialIntegral κ y*hurwitzRadialRemainder κ y/(y:ℂ) := by
  let K (t:ℝ):=hurwitzRadialKernel κ 1 (vertical x t)
  have nz (t:ℝ) : vertical x t≠0:=fun h=>by have z:=congrArg Complex.re h;simp at z;linarith
  have vc : Continuous (vertical x) := by unfold vertical;fun_prop
  have hc : Continuous K := by
    apply continuous_iff_continuousAt.mpr;intro u
    have an:=(hurwitz_radial_numerator_analytic (κ:=κ) (y:=1) (by norm_num) (z:=vertical x u) (by simp;linarith)).continuousAt
    exact ((an.div (continuousAt_id.pow 2) (pow_ne_zero _ (nz u))).comp vc.continuousAt).congr
      (Filter.Eventually.of_forall fun t=>hurwitz_radial_kernel_regular (nz t))
  obtain ⟨C,cp,h⟩:=hurwitz_radial_strip_bound κ xp xl
  have gauss : Integrable (fun t:ℝ=>Real.exp (-(1/2)*t^2)) := integrable_exp_neg_mul_sq (by norm_num)
  have ki : Integrable K := (gauss.const_mul C).mono' hc.aestronglyMeasurable (.of_forall (fun t=>by
    simpa only [Real.one_rpow,mul_one,K] using h (y:=1) zero_lt_one x t (by linarith) (by linarith) (by simpa only [vertical_re] using Complex.re_le_norm (vertical x t))))
  have rem (t:ℝ) : mellin (hurwitzRadialRemainder κ) (-vertical x t)=hurwitzRadialKernel κ 1 (-vertical x t) := by
    rw [show -vertical x t=vertical (-x) (-t) by unfold vertical;push_cast;ring]
    exact hurwitz_radial_remainder_mellin κ xp xl (-t)
  have pair:=inverse_product x ki (remainder_convergent κ (z:= -(x:ℂ)) (by simp;linarith) (by simp;linarith))
  simp_rw [rem] at pair
  rw [←pair,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y yp
  dsimp only
  rw [positive_line κ xp xl yp,hurwitzRadialLine]
  dsimp only [K];ring

end YoungWu
end

-- PositiveRadialMellin
section
open Complex Real MeasureTheory Set Filter Asymptotics
open scoped Topology
namespace YoungWu



private theorem line_gauss (κ:ℕ) {x:ℝ} (xp:0<x) (xl:x<1/2) :
    ∃C:ℝ,0≤C ∧ ∀ t:ℝ,‖hurwitzRadialKernel κ 1 (vertical x t)‖≤C*Real.exp (-(1/2)*t^2) := by
  obtain ⟨C,c0,h⟩:=hurwitz_radial_strip_bound κ xp xl
  refine ⟨C,c0,fun t=>?_⟩
  simpa only [Real.one_rpow,mul_one] using h (y:=1) zero_lt_one x t (by linarith) (by linarith) (by simpa only [vertical_re] using Complex.re_le_norm (vertical x t))

theorem hurwitz_radial_positive_envelope (κ:ℕ) {x:ℝ} (xp:0<x) (xl:x<1/2) :
    ∃C:ℝ,0≤C ∧ ∀{y:ℝ},0<y → ‖hurwitzRadialIntegral κ y‖≤C*y^(-x) ∧
      ‖(y:ℂ)*deriv (hurwitzRadialIntegral κ) y‖≤C*y^(-x) := by
  obtain ⟨B,b0,b⟩:=line_gauss κ xp xl
  obtain ⟨C,c0,g⟩:=hurwitz_radial_line_derivative κ (x:=x) (by linarith) xp.ne' b0 b
  refine ⟨C,c0,fun {y} yp=>?_⟩
  have eq : hurwitzRadialIntegral κ=ᶠ[𝓝 y] hurwitzRadialLine κ x:=(eventually_gt_nhds yp).mono (fun a hp=>positive_line κ xp xl hp)
  rw [eq.eq_of_nhds,eq.deriv_eq];exact (g yp).2

private theorem radial_convergent (κ:ℕ) {z:ℂ} (zp:0<z.re) (zl:z.re<1/2) :
    MellinConvergent (hurwitzRadialIntegral κ) z := by
  let a:=(z.re+1/2)/2
  let b:=z.re/2
  obtain ⟨A,_,ua⟩:=hurwitz_radial_positive_envelope κ (x:=a) (by dsimp [a];linarith) (by dsimp [a];linarith)
  obtain ⟨B,_,ub⟩:=hurwitz_radial_positive_envelope κ (x:=b) (by dsimp [b];linarith) (by dsimp [b];linarith)
  obtain ⟨_,_,df⟩:=hurwitz_radial_near_derivative κ (by norm_num : (0:ℝ)<1/4) (by norm_num)
  have ct : ContinuousOn (hurwitzRadialIntegral κ) (Ioi 0):=fun y hy=>(df hy).1.continuousAt.continuousWithinAt
  apply mellinConvergent_of_isBigO_rpow (a:=a) (b:=b) (ct.locallyIntegrableOn measurableSet_Ioi)
  · apply IsBigO.of_bound A;filter_upwards [eventually_gt_atTop (0:ℝ)] with y yp
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg yp.le _)] using (ua yp).1
  · dsimp [a];linarith
  · apply IsBigO.of_bound B;filter_upwards [self_mem_nhdsWithin] with y (yp:0<y)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg yp.le _)] using (ub yp).1
  · dsimp [b];linarith

theorem hurwitz_positive_radial_mellin (κ:ℕ) {z:ℂ} (zp:0<z.re) (zl:z.re<1/2) :
    HasMellin (hurwitzRadialIntegral κ) z (hurwitzRadialKernel κ 1 z) := by
  refine ⟨radial_convergent κ zp zl,?_⟩
  let x:=z.re
  have az (t:ℝ) : vertical x t≠0:=fun e=>by have k:=congrArg Complex.re e;simp [x] at k;linarith
  have vc : Continuous (vertical x):=by unfold vertical;fun_prop
  have hc : Continuous (fun t=>hurwitzRadialKernel κ 1 (vertical x t)) := by
    apply continuous_iff_continuousAt.mpr;intro u
    have an:=(hurwitz_radial_numerator_analytic (κ:=κ) (y:=1) (by norm_num) (z:=vertical x u) (by simp [x];linarith)).continuousAt
    exact ((an.div (continuousAt_id.pow 2) (pow_ne_zero _ (az u))).comp vc.continuousAt).congr
      (Filter.Eventually.of_forall fun t=>hurwitz_radial_kernel_regular (az t))
  obtain ⟨C,_,h⟩:=line_gauss κ zp zl
  have gauss:Integrable (fun t:ℝ=>Real.exp (-(1/2)*t^2)):=integrable_exp_neg_mul_sq (by norm_num)
  have i : Integrable (fun t=>hurwitzRadialKernel κ 1 (vertical x t)) := (gauss.const_mul C).mono' hc.aestronglyMeasurable (.of_forall h)
  have e:=mellin_from_inverse x (radial_convergent κ (z:=(x:ℂ)) zp zl) i hc
    (fun y yp=>(line_inverse κ x y).trans (positive_line κ zp zl yp).symm) z.im
  simpa only [x,vertical,Complex.re_add_im] using e

private theorem parity_mellin (κ:ℕ) {z:ℂ} (zp:1/2<z.re) (zl:z.re<1) :
    HasMellin (hurwitzNormalizedParityProfile κ) z (hurwitzRadialKernel κ 1 (z-1/2)) := by
  let a:ℂ:= -(1/2)
  have e:=hurwitz_positive_radial_mellin κ (z:=z+a) (by dsimp [a];norm_num;linarith) (by dsimp [a];norm_num;linarith)
  have cp {y:ℝ} (yp:0<y) : (y:ℂ)^a=((Real.sqrt y:ℂ))⁻¹ := by
    dsimp only [a];rw [Complex.cpow_neg]
    congr 1
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow yp.le];norm_num
  have eq {y:ℝ} (yp:0<y) : hurwitzNormalizedParityProfile κ y=(y:ℂ)^a • hurwitzRadialIntegral κ y := by
    rw [cp yp,smul_eq_mul,hurwitzNormalizedParityProfile,div_eq_mul_inv,mul_comm]
  have c:=MellinConvergent.cpow_smul (f:=hurwitzRadialIntegral κ) (s:=z) (a:=a) |>.2 e.1
  constructor
  · apply IntegrableOn.congr_fun c _ measurableSet_Ioi
    intro y hy;dsimp only;rw [eq hy]
  · have m:=mellin_cpow_smul (hurwitzRadialIntegral κ) z a
    rw [←show z+a=z-1/2 by rfl,←e.2,←m]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy;dsimp only;rw [eq hy]

theorem hurwitz_signed_profile_mellin (s:Bool) {z:ℂ} (zp:1/2<z.re) (zl:z.re<1) :
    HasMellin (hurwitzNormalizedSignedProfile s) z
      ((hurwitzRadialKernel 0 1 (z-1/2)+(if s then -(1:ℂ) else 1)*hurwitzRadialKernel 1 1 (z-1/2))/2) := by
  have a:=parity_mellin 0 zp zl
  have b:=parity_mellin 1 zp zl
  let k:ℂ:=if s then -1 else 1
  have kb:=hasMellin_const_smul b.1 k
  have sum:=hasMellin_add a.1 kb.1
  constructor
  · exact sum.1.div_const 2
  · change mellin (fun x=>(hurwitzNormalizedParityProfile 0 x+k • hurwitzNormalizedParityProfile 1 x)/2) z=_
    rw [mellin_div_const]
    have h:=sum.2
    rw [kb.2,a.2,b.2] at h
    exact congrArg (fun v:ℂ=>v/2) h

end YoungWu
end

-- RadialAngularConvolution
section
open Complex Real MeasureTheory Set Filter
open scoped Topology
namespace YoungWu



noncomputable def hurwitzProfileTransform (s:Bool) (z:ℂ) :=
  (hurwitzRadialKernel 0 1 (z-1/2)+(if s then -(1:ℂ) else 1)*hurwitzRadialKernel 1 1 (z-1/2))/2

private theorem transform_integrable (s:Bool) {x:ℝ} (xp:1/2<x) (xl:x<1) :
    Integrable (fun t=>hurwitzProfileTransform s (vertical x t)) := by
  let b:=x-1/2
  have bp : 0<b:=by dsimp [b];linarith
  have bl : b<1/2:=by dsimp [b];linarith
  have vi (t:ℝ) : vertical x t-(1/2:ℂ)=vertical b t:=by dsimp [vertical,b];push_cast;ring
  have one (κ:ℕ) : Integrable (fun t=>hurwitzRadialKernel κ 1 (vertical b t)) := by
    let K (t:ℝ):=hurwitzRadialKernel κ 1 (vertical b t)
    have nz (t:ℝ) : vertical b t≠0:=fun e=>by have g:=congrArg Complex.re e;simp at g;linarith
    have vc : Continuous (vertical b) := by unfold vertical;fun_prop
    have hc : Continuous K := by
      apply continuous_iff_continuousAt.mpr;intro u
      have an:=(hurwitz_radial_numerator_analytic (κ:=κ) (y:=1) (by norm_num) (z:=vertical b u) (by simp;linarith)).continuousAt
      exact ((an.div (continuousAt_id.pow 2) (pow_ne_zero _ (nz u))).comp vc.continuousAt).congr
        (Filter.Eventually.of_forall fun t=>hurwitz_radial_kernel_regular (nz t))
    obtain ⟨C,_,h⟩:=line_gauss κ bp bl
    have g:Integrable (fun t:ℝ=>Real.exp (-(1/2)*t^2)):=integrable_exp_neg_mul_sq (by norm_num)
    exact (g.const_mul C).mono' hc.aestronglyMeasurable (.of_forall h)
  simp only [hurwitzProfileTransform,vi]
  exact ((one 0).add ((one 1).const_mul _)).div_const _

private theorem profile_continuous (s:Bool) {x:ℝ} (xp:0<x) : ContinuousAt (hurwitzNormalizedSignedProfile s) x := by
  have av (κ:ℕ) : ContinuousAt (hurwitzNormalizedParityProfile κ) x := by
    obtain ⟨_,_,h⟩:=hurwitz_radial_near_derivative κ (by norm_num : (0:ℝ)<1/4) (by norm_num)
    exact (h xp).1.continuousAt.div (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr xp).ne')
  exact ((av 0).add (continuousAt_const.mul (av 1))).div_const 2

noncomputable def hurwitzAngularRadialConvolution (s t:Bool) (d:ℝ) : ℂ :=
  ∫ y in Ioi (0:ℝ),hurwitzNormalizedSignedProfile t (d/y)*hurwitzNormalizedSignedProfile s y/(y:ℂ)

set_option maxHeartbeats 800000 in

theorem hurwitz_angular_radial_convolution (s t:Bool) {x d:ℝ} (dp:0<d) (xp:1/2<x) (xl:x<1) :
    hurwitzAngularRadialConvolution s t d=(2*(Real.pi:ℂ))⁻¹*
      ∫v:ℝ,hurwitzProfileTransform s (vertical x v)*hurwitzProfileTransform t (vertical x v)*(d:ℂ)^(-vertical x v) := by
  let f:=hurwitzNormalizedSignedProfile s
  let g:=hurwitzNormalizedSignedProfile t
  let h (y:ℝ):=g (d*y⁻¹)
  let K (v:ℝ):=hurwitzProfileTransform s (vertical x v)
  have q (j:Bool) (v:ℝ) : mellin (hurwitzNormalizedSignedProfile j) (vertical x v)=hurwitzProfileTransform j (vertical x v):=
    (hurwitz_signed_profile_mellin j (by simpa only [vertical_re] using xp) (by simpa only [vertical_re] using xl)).2
  have cf (j:Bool) : MellinConvergent (hurwitzNormalizedSignedProfile j) (x:ℂ) := (hurwitz_signed_profile_mellin j xp xl).1
  have ki : Integrable K:=transform_integrable s xp xl
  have fi : VerticalIntegrable (mellin f) x :=by
    change Integrable (fun v=>mellin f (vertical x v))
    simpa only [f,q] using ki
  have inv {y:ℝ} (yp:0<y) : (2*(Real.pi:ℂ))⁻¹*(∫v:ℝ,K v*(y:ℂ)^(-vertical x v))=f y := by
    apply Eq.trans _ (mellinInv_mellin_eq x f yp (cf s) fi (profile_continuous s yp))
    unfold mellinInv
    rw [←Complex.coe_smul,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat,one_div]
    apply congrArg (fun a:ℂ=>(2*(Real.pi:ℂ))⁻¹*a)
    apply integral_congr_ae
    exact .of_forall (fun v=>by change K v*_=_*mellin f (vertical x v);rw [show mellin f (vertical x v)=K v from q s v,mul_comm];rfl)
  have hi : MellinConvergent h (-(x:ℂ)) := by
    let G (y:ℝ):=g (d*y)
    have ge : MellinConvergent G (x:ℂ):=(MellinConvergent.comp_mul_left dp).mpr (cf t)
    have tr := (MellinConvergent.comp_rpow (f:=G) (s:= -(x:ℂ)) (a:= -1) (by norm_num)).2 (by simpa using ge)
    simpa only [Real.rpow_neg_one,G,h] using tr
  have mh (v:ℝ) : mellin h (-vertical x v)=(d:ℂ)^(-vertical x v)*hurwitzProfileTransform t (vertical x v) := by
    change mellin (fun y=>(fun w=>g (d*w)) y⁻¹) (-vertical x v)=_
    rw [mellin_comp_inv (fun w=>g (d*w)) (-vertical x v),neg_neg,mellin_comp_mul_left g _ dp,smul_eq_mul]
    exact congrArg _ (q t v)
  have pair:=inverse_product x ki hi
  simp_rw [mh] at pair
  rw [hurwitzAngularRadialConvolution]
  calc
    _=∫ y in Ioi (0:ℝ),(2*(Real.pi:ℂ))⁻¹*((h y/(y:ℂ))*(∫v:ℝ,K v*(y:ℂ)^(-vertical x v))) :=by
      apply setIntegral_congr_fun measurableSet_Ioi;intro y yp
      change h y*f y/(y:ℂ)=_
      rw [←inv yp];ring
    _=_:=by
      rw [MeasureTheory.integral_const_mul,pair]
      apply congrArg (fun q:ℂ=>(2*(Real.pi:ℂ))⁻¹*q)
      apply integral_congr_ae;exact .of_forall (fun v=>by dsimp only [K];ring)

end YoungWu
end

-- AngularBetaIntegral
section
open Complex Real Set MeasureTheory
namespace YoungWu

theorem hurwitz_sum_chord_beta {s:ℂ} (sl:s.re<1) :
    let f (a:ℝ):=(a:ℂ)^(-s)*((1-a:ℝ):ℂ)^(-s)
    IntegrableOn f (Ioo 0 1) ∧ (∫a in Ioo (0:ℝ) 1,f a)=betaIntegral (1-s) (1-s) := by
  intro f
  have h : 0<(1-s).re:=by simp;linarith
  have i:=(betaIntegral_convergent h h).def'
  rw [uIoc_of_le (by norm_num : (0:ℝ)≤1),integrableOn_Ioc_iff_integrableOn_Ioo] at i
  have e : (fun a:ℝ=>(a:ℂ)^(1-s-1)*(1-(a:ℂ))^(1-s-1))=f:=by
    funext a;simp [f,show (1:ℂ)-s-1= -s by ring]
  constructor
  · rwa [←e]
  · rw [betaIntegral,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_Ioc_eq_integral_Ioo,e]

theorem hurwitz_difference_chord_beta {s:ℂ} (sp:1/2<s.re) (sl:s.re<1) :
    let f (a:ℝ):=(a:ℂ)^(-s)*((1+a:ℝ):ℂ)^(-s)
    IntegrableOn f (Ioi 0) ∧ (∫a in Ioi (0:ℝ),f a)=betaIntegral (1-s) (2*s-1) := by
  intro f
  let g (a:ℝ):=a/(1+a)
  let D (a:ℝ):=((1+a)^2)⁻¹
  let b (a:ℝ):=(a:ℂ)^(1-s-1)*(1-(a:ℂ))^(2*s-1-1)
  have img : g '' Ioi 0=Ioo 0 1 := by
    ext y;constructor
    · rintro ⟨a,(ap:0<a),rfl⟩
      exact ⟨div_pos ap (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
    · rintro ⟨(yp:0<y),(yl:y<1)⟩
      refine ⟨y/(1-y),div_pos yp (sub_pos.mpr yl),?_⟩
      dsimp [g];field_simp [show 1-y≠0 by linarith];ring
  have inj : InjOn g (Ioi 0) := by
    intro a (ap:0<a) b (bp:0<b) e
    have eq:=(div_eq_div_iff (by positivity : 1+a≠0) (by positivity : 1+b≠0)).mp e
    linarith
  have der (a:ℝ) (hp:a∈Ioi (0:ℝ)) : HasDerivWithinAt g (D a) (Ioi 0) a := by
    have ap : 0<a:=hp
    apply HasDerivAt.hasDerivWithinAt
    have h := (hasDerivAt_id' a).div ((hasDerivAt_id' a).const_add 1) (by positivity : 1+a≠0)
    exact h.congr_deriv (by dsimp [D];ring)
  have term (a:ℝ) (hp:a∈Ioi (0:ℝ)) : |D a| • b (g a)=f a := by
    have ap : 0<a:=hp
    let t:=1+a
    have tp : 0<t:=by dsimp [t];positivity
    have tn : (t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr tp.ne'
    have e : (1:ℂ)-(g a:ℂ)=((t:ℂ))⁻¹:=by dsimp only [g,t];push_cast;field_simp [show (1:ℂ)+(a:ℂ)≠0 by exact_mod_cast tp.ne'];ring
    have d : ((|D a|:ℝ):ℂ)=(t:ℂ)^(-(2:ℂ)) := by rw [abs_of_nonneg (by dsimp [D];positivity),Complex.cpow_neg,Complex.cpow_ofNat];dsimp [D,t];push_cast;rfl
    dsimp only [b,f];rw [←Complex.coe_smul,d,smul_eq_mul,e]
    change (t:ℂ)^(-(2:ℂ))*(((a/t:ℝ):ℂ)^(1-s-1)*((t:ℂ)⁻¹)^(2*s-1-1))=(a:ℂ)^(-s)*(t:ℂ)^(-s)
    rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg ap.le tp.le,Complex.inv_cpow_ofReal_nonneg tp.le,show (1:ℂ)-s-1= -s by ring]
    simp only [div_eq_mul_inv,←Complex.cpow_neg]
    calc
      _=(a:ℂ)^(-s)*((t:ℂ)^(-(2:ℂ))*((t:ℂ)^(- -s)*(t:ℂ)^(-(2*s-1-1)))) :=by ring
      _=_:=by rw [←Complex.cpow_add _ _ tn,←Complex.cpow_add _ _ tn];congr 2;ring
  have bi : IntegrableOn b (Ioo 0 1) :=by
    have i:=(betaIntegral_convergent (u:=1-s) (v:=2*s-1) (by simp;linarith) (by simp;linarith)).def'
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1),integrableOn_Ioc_iff_integrableOn_Ioo] at i
    exact i
  have pi:=(integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi der inj b).mp (img.symm ▸ bi)
  refine ⟨pi.congr_fun term measurableSet_Ioi,?_⟩
  rw [betaIntegral,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_Ioc_eq_integral_Ioo,←img,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi der inj]
  symm;exact setIntegral_congr_fun measurableSet_Ioi term

end YoungWu
end

-- AngularMellinSwap
section
open Complex Real MeasureTheory Set Filter
open scoped Topology
namespace YoungWu



theorem hurwitz_mellin_factor_fubini {A:Set ℝ} (am:MeasurableSet A) (x:ℝ) (k u:ℝ→ℂ) (d:ℝ→ℝ)
    (dm:Measurable d) (dp:∀a∈A,0<d a) (ki:Integrable k)
    (ui:IntegrableOn (fun a=>u a*(d a:ℂ)^(-(x:ℂ))) A) :
    (∫a in A,u a*(∫v:ℝ,k v*(d a:ℂ)^(-vertical x v)))=
    ∫v:ℝ,k v*(∫a in A,u a*(d a:ℂ)^(-vertical x v)) := by
  let g (a:ℝ):=u a*(d a:ℂ)^(-(x:ℂ))
  let phase (a v:ℝ):=Complex.exp (-(v:ℂ)*(Real.log (d a):ℂ)*I)
  let F (a v:ℝ):=g a*k v*phase a v
  have mp : Measurable (Function.uncurry phase):=by dsimp [Function.uncurry,phase];fun_prop
  have pn (a v:ℝ) : ‖phase a v‖=1:=by simp [phase,Complex.norm_exp]
  have pi : Integrable (Function.uncurry F) ((volume.restrict A).prod volume):=by
    have i:=ui.mul_prod ki
    apply i.norm.mono' (i.aestronglyMeasurable.mul mp.aestronglyMeasurable) (.of_forall ?_)
    intro z;change ‖g z.1*k z.2*phase z.1 z.2‖≤‖g z.1*k z.2‖
    rw [norm_mul,pn,mul_one]
  have pow (a:ℝ) (ha:a∈A) (v:ℝ) : (d a:ℂ)^(-vertical x v)=(d a:ℂ)^(-(x:ℂ))*phase a v:=by
    have nd:=Complex.ofReal_ne_zero.mpr (dp a ha).ne'
    rw [show -vertical x v= -(x:ℂ)+(-(v:ℂ)*I) by unfold vertical;ring,Complex.cpow_add _ _ nd]
    apply congrArg (fun w:ℂ=>(d a:ℂ)^(-(x:ℂ))*w)
    rw [Complex.cpow_def_of_ne_zero nd,←Complex.ofReal_log (dp a ha).le];congr 1;ring
  calc
    _=∫a in A,∫v:ℝ,F a v:=by
      apply setIntegral_congr_fun am;intro a ha
      dsimp only
      rw [←MeasureTheory.integral_const_mul];apply integral_congr_ae
      exact .of_forall (fun v=>by dsimp only;rw [pow a ha v];dsimp only [F,g];ring)
    _=∫v:ℝ,∫a in A,F a v:=integral_integral_swap pi
    _=_:=by
      apply integral_congr_ae;apply Filter.Eventually.of_forall;intro v
      dsimp only
      rw [←MeasureTheory.integral_const_mul];apply setIntegral_congr_fun am;intro a ha
      dsimp only
      rw [pow a ha v];dsimp only [F,g];ring

private theorem transform_bound (s:Bool) {x:ℝ} (xp:1/2<x) (xl:x<1) :
    ∃C:ℝ,0≤C ∧ ∀v:ℝ,‖hurwitzProfileTransform s (vertical x v)‖≤C*Real.exp (-(1/2)*v^2) :=by
  let b:=x-1/2
  have bp : 0<b:=by dsimp [b];linarith
  have bl : b<1/2:=by dsimp [b];linarith
  obtain ⟨A,ap,ha⟩:=line_gauss 0 bp bl
  obtain ⟨B,bp',hb⟩:=line_gauss 1 bp bl
  refine ⟨(A+B)/2,by positivity,fun v=>?_⟩
  have ve : vertical x v-1/2=vertical b v :=by dsimp [b,vertical];push_cast;ring
  have cn : ‖if s then -(1:ℂ) else 1‖=1:=by cases s <;> simp
  rw [hurwitzProfileTransform,ve,norm_div,Complex.norm_ofNat]
  apply (div_le_div_of_nonneg_right (norm_add_le ..) (by norm_num : (0:ℝ)≤2)).trans
  rw [norm_mul,cn,one_mul];nlinarith only [ha v,hb v]

theorem hurwitz_profile_product_gaussian (s t:Bool) {x:ℝ} (xp:1/2<x) (xl:x<1) :
    ∃C:ℝ,0≤C ∧ ∀v:ℝ,‖hurwitzProfileTransform s (vertical x v)*hurwitzProfileTransform t (vertical x v)‖≤
      C*Real.exp (-(1/2)*v^2) := by
  obtain ⟨A,a0,ha⟩:=transform_bound s xp xl
  obtain ⟨B,b0,hb⟩:=transform_bound t xp xl
  refine ⟨A*B,mul_nonneg a0 b0,fun v=>?_⟩
  have h:= (hb v).trans (mul_le_of_le_one_right b0 (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg v])))
  rw [norm_mul];exact (mul_le_mul (ha v) h (norm_nonneg _) (mul_nonneg a0 (exp_nonneg _))).trans_eq (by ring)

theorem hurwitz_profile_product_integrable (s t:Bool) {x:ℝ} (xp:1/2<x) (xl:x<1) :
    Integrable (fun v=>hurwitzProfileTransform s (vertical x v)*hurwitzProfileTransform t (vertical x v)) :=by
  obtain ⟨C,_,H⟩:=hurwitz_profile_product_gaussian s t xp xl
  have i:Integrable (fun v:ℝ=>Real.exp (-(1/2)*v^2)):=integrable_exp_neg_mul_sq (by norm_num)
  exact (i.const_mul C).mono' ((transform_integrable s xp xl).aestronglyMeasurable.mul
    (transform_integrable t xp xl).aestronglyMeasurable) (.of_forall H)

end YoungWu
end

-- AngularLayerMellin
section
open Complex Real MeasureTheory Set Filter
open scoped Topology
namespace YoungWu

def hurwitzUnitChordDomain (diff:Bool) : Set ℝ := if diff then Ioi 0 else Ioo 0 1
def hurwitzUnitChordProduct (diff:Bool) (a:ℝ) := a*(if diff then 1+a else 1-a)
noncomputable def hurwitzUnitChordBeta (diff:Bool) (z:ℂ) :=
  if diff then betaIntegral (1-z) (2*z-1) else betaIntegral (1-z) (1-z)
noncomputable def hurwitzAngularLayer (diff s t:Bool) (y:ℝ) :=
  (y:ℂ)*∫a in hurwitzUnitChordDomain diff,hurwitzAngularRadialConvolution s t (y^2*hurwitzUnitChordProduct diff a)

private theorem chord_domain (diff:Bool) : MeasurableSet (hurwitzUnitChordDomain diff) := by
  cases diff <;> simp [hurwitzUnitChordDomain]
private theorem chord_meas (diff:Bool) : Measurable (hurwitzUnitChordProduct diff) := by
  cases diff <;> unfold hurwitzUnitChordProduct <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
private theorem chord_pos (diff:Bool) {a:ℝ} (h:a∈hurwitzUnitChordDomain diff) : 0<hurwitzUnitChordProduct diff a :=by
  cases diff
  · change a∈Ioo (0:ℝ) 1 at h;exact mul_pos h.1 (sub_pos.mpr h.2)
  · change 0<a at h;change 0<a*(1+a);exact mul_pos h (by linarith)

private theorem chord_beta (diff:Bool) {z:ℂ} (zp:1/2<z.re) (zl:z.re<1) :
    let F (a:ℝ):=(hurwitzUnitChordProduct diff a:ℂ)^(-z)
    IntegrableOn F (hurwitzUnitChordDomain diff) ∧ (∫a in hurwitzUnitChordDomain diff,F a)=hurwitzUnitChordBeta diff z :=by
  intro F
  cases diff
  · have h:=hurwitz_sum_chord_beta zl
    have e (a:ℝ) (h:a∈Ioo (0:ℝ) 1) : F a=(a:ℂ)^(-z)*((1-a:ℝ):ℂ)^(-z) := by
      change ((a*(1-a):ℝ):ℂ)^(-z)=_
      rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg h.1.le (sub_nonneg.mpr h.2.le)]
    exact ⟨h.1.congr_fun (fun a ha=>(e a ha).symm) measurableSet_Ioo,(setIntegral_congr_fun measurableSet_Ioo e).trans h.2⟩
  · have h:=hurwitz_difference_chord_beta zp zl
    have e (a:ℝ) (h:a∈Ioi (0:ℝ)) : F a=(a:ℂ)^(-z)*((1+a:ℝ):ℂ)^(-z) :=by
      change ((a*(1+a):ℝ):ℂ)^(-z)=_
      rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (show 0<a from h).le (by linarith only [show 0<a from h])]
    exact ⟨h.1.congr_fun (fun a ha=>(e a ha).symm) measurableSet_Ioi,(setIntegral_congr_fun measurableSet_Ioi e).trans h.2⟩

private theorem beta_measurable (diff:Bool) {x:ℝ} (xp:1/2<x) (xl:x<1) :
    Measurable (fun v=>hurwitzUnitChordBeta diff (vertical x v)) := by
  let F (z:ℝ×ℝ):=(hurwitzUnitChordProduct diff z.2:ℂ)^(-vertical x z.1)
  have cm:=chord_meas diff
  have fm : Measurable F:=by dsimp [F,vertical];fun_prop
  have i:=fm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (hurwitzUnitChordDomain diff))
  have eq : (fun v:ℝ=>∫a in hurwitzUnitChordDomain diff,F (v,a))=(fun v=>hurwitzUnitChordBeta diff (vertical x v)):=by
    funext v;exact (chord_beta diff (z:=vertical x v) (by simpa only [vertical_re] using xp) (by simpa only [vertical_re] using xl)).2
  rw [←eq];exact i.measurable

private theorem beta_bounded (diff:Bool) {x:ℝ} (xp:1/2<x) (xl:x<1) :
    ∃ B:ℝ,0≤B ∧ ∀v:ℝ,‖hurwitzUnitChordBeta diff (vertical x v)‖≤B :=by
  let Q:=hurwitzUnitChordProduct diff
  let D:=hurwitzUnitChordDomain diff
  let B:=∫a in D,‖(Q a:ℂ)^(-(x:ℂ))‖
  refine ⟨B,integral_nonneg (fun _=>norm_nonneg _),fun v=>?_⟩
  rw [←(chord_beta diff (z:=vertical x v) (by simpa only [vertical_re] using xp) (by simpa only [vertical_re] using xl)).2]
  apply (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun (chord_domain diff) ?_)
  intro a ha;dsimp only [Q]
  simp only [Complex.norm_cpow_eq_rpow_re_of_pos (chord_pos diff ha),Complex.neg_re,vertical_re,Complex.ofReal_re]

theorem hurwitz_angular_layer_mellin (diff s t:Bool) {x y:ℝ} (xp:1/2<x) (xl:x<1) (yp:0<y) :
    hurwitzAngularLayer diff s t y=(2*(Real.pi:ℂ))⁻¹*∫v:ℝ,
      (hurwitzProfileTransform s (vertical x v)*hurwitzProfileTransform t (vertical x v)*hurwitzUnitChordBeta diff (vertical x v))*
        (y:ℂ)^(1-2*vertical x v) :=by
  let k (v:ℝ):=hurwitzProfileTransform s (vertical x v)*hurwitzProfileTransform t (vertical x v)
  let D:=hurwitzUnitChordDomain diff
  let Q:=hurwitzUnitChordProduct diff
  let d (a:ℝ):=y^2*Q a
  have Dm:=chord_domain diff
  have dm : Measurable d:=measurable_const.mul (chord_meas diff)
  have dp (a:ℝ) (ha:a∈D) : 0<d a:=mul_pos (sq_pos_of_pos yp) (chord_pos diff ha)
  have scale (z:ℂ) (a:ℝ) (ha:a∈D) : (d a:ℂ)^(-z)=(y:ℂ)^(-2*z)*(Q a:ℂ)^(-z) :=by
    dsimp only [d]
    rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (sq_nonneg y) (chord_pos diff ha).le,←show y*y=y^2 by ring,
      Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg yp.le yp.le,←Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr yp.ne')]
    congr 2;ring
  have ui : IntegrableOn (fun a=>(1:ℂ)*(d a:ℂ)^(-(x:ℂ))) D:=by
    have i : IntegrableOn (fun a=>(y:ℂ)^(-2*(x:ℂ))*(Q a:ℂ)^(-(x:ℂ))) D := ((chord_beta diff (z:=(x:ℂ)) xp xl).1).const_mul _
    apply i.congr_fun _ Dm;intro a ha;dsimp only;rw [one_mul,scale (x:ℂ) a ha]
  have beta (z:ℂ) (zl':1/2<z.re) (zr':z.re<1) :
      (∫a in D,(d a:ℂ)^(-z))=(y:ℂ)^(-2*z)*hurwitzUnitChordBeta diff z :=by
    rw [setIntegral_congr_fun Dm (f:=fun a=>(d a:ℂ)^(-z)) (scale z),MeasureTheory.integral_const_mul]
    rw [(chord_beta diff zl' zr').2]
  have sw:=hurwitz_mellin_factor_fubini Dm x k (fun _=>1) d dm dp (hurwitz_profile_product_integrable s t xp xl) ui
  simp only [one_mul] at sw
  have ph (v:ℝ) : (y:ℂ)*(y:ℂ)^(-2*vertical x v)=(y:ℂ)^(1-2*vertical x v) :=by
    calc _=(y:ℂ)^(1:ℂ)*(y:ℂ)^(-2*vertical x v):=by rw [Complex.cpow_one]
         _=_:=by rw [←Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr yp.ne')];congr 1;ring
  change (y:ℂ)*(∫a in D,hurwitzAngularRadialConvolution s t (d a))=_
  rw [setIntegral_congr_fun Dm (f:=fun a=>hurwitzAngularRadialConvolution s t (d a))
    (fun a ha=>hurwitz_angular_radial_convolution s t (dp a ha) xp xl),MeasureTheory.integral_const_mul]
  change (y:ℂ)*((2*(Real.pi:ℂ))⁻¹*(∫a in D,∫v:ℝ,k v*(d a:ℂ)^(-vertical x v)))=_
  rw [sw,mul_left_comm,←MeasureTheory.integral_const_mul]
  apply congrArg (fun z:ℂ=>(2*(Real.pi:ℂ))⁻¹*z)
  apply integral_congr_ae;apply Filter.Eventually.of_forall;intro v
  dsimp only
  rw [beta (vertical x v) (by simpa only [vertical_re] using xp) (by simpa only [vertical_re] using xl),←ph]
  dsimp only [k];ring

end YoungWu
end

-- AngularLayerDerivative
section
open Complex Real MeasureTheory Set Filter
open scoped Topology
namespace YoungWu


noncomputable def hurwitzAngularLayerKernel (diff s t:Bool) (z:ℂ) :=
  hurwitzProfileTransform s z*hurwitzProfileTransform t z*hurwitzUnitChordBeta diff z

private theorem layer_gauss (diff s t:Bool) {x:ℝ} (xp:1/2<x) (xl:x<1) :
    ∃C:ℝ,0≤C ∧ ∀v:ℝ,‖hurwitzAngularLayerKernel diff s t (vertical x v)‖≤C*Real.exp (-(1/2)*v^2) := by
  obtain ⟨C,c0,H⟩:=hurwitz_profile_product_gaussian s t xp xl
  obtain ⟨B,b0,G⟩:=beta_bounded diff xp xl
  refine ⟨C*B,mul_nonneg c0 b0,fun v=>?_⟩
  rw [hurwitzAngularLayerKernel,norm_mul]
  exact (mul_le_mul (H v) (G v) (norm_nonneg _) (mul_nonneg c0 (exp_nonneg _))).trans_eq (by ring)

private theorem layer_integrable (diff s t:Bool) {x:ℝ} (xp:1/2<x) (xl:x<1) :
    let K (v:ℝ):=hurwitzAngularLayerKernel diff s t (vertical x v)
    let Z (v:ℝ):=1-2*vertical x v
    Integrable K ∧ Integrable (fun v=>K v*Z v) := by
  intro K Z
  obtain ⟨C,c0,H⟩:=layer_gauss diff s t xp xl
  let G (v:ℝ):=Real.exp (-(1/2)*v^2)
  have gi : Integrable G:=integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)
  have gti : Integrable (fun t:ℝ=>|t| *G t) :=by simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)] using
    (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).norm
  have km : AEStronglyMeasurable K volume:=(hurwitz_profile_product_integrable s t xp xl).aestronglyMeasurable.mul (beta_measurable diff xp xl).aestronglyMeasurable
  have zc : Continuous Z:=by dsimp [Z,vertical];fun_prop
  refine ⟨(gi.const_mul C).mono' km (.of_forall H),?_⟩
  have zlim (v:ℝ) : ‖Z v‖≤(1+2*|x|)+2*|v|:=by
    have h:‖vertical x v‖≤|x|+|v|:=by simpa only [vertical_re,vertical_im] using Complex.norm_le_abs_re_add_abs_im (vertical x v)
    apply (norm_sub_le (1:ℂ) (2*vertical x v)).trans
    rw [norm_one,norm_mul,Complex.norm_ofNat];linarith
  have dom := ((gi.const_mul (1+2*|x|)).add (gti.const_mul 2)).const_mul C
  apply dom.mono' (km.mul zc.aestronglyMeasurable) (.of_forall ?_)
  intro v;change ‖K v*Z v‖≤C*((1+2*|x|)*G v+2*(|v| *G v));rw [norm_mul]
  exact (mul_le_mul (H v) (zlim v) (norm_nonneg _) (mul_nonneg c0 (exp_nonneg _))).trans_eq (by dsimp only [G];ring)

theorem hurwitz_angular_layer_derivative (diff s t:Bool) {x y:ℝ} (xp:1/2<x) (xl:x<1) (yp:0<y) :
    let z (v:ℝ):=vertical x v
    let K (v:ℝ):=hurwitzAngularLayerKernel diff s t (z v)
    HasDerivAt (hurwitzAngularLayer diff s t) ((2*(Real.pi:ℂ))⁻¹*∫v:ℝ,
      (K v*(1-2*z v))*(y:ℂ)^(-2*z v)) y :=by
  intro z K
  let c:=(2*(Real.pi:ℂ))⁻¹
  let w (v:ℝ):=1-2*z v
  let r:ℝ:=1-2*x
  have wr (v:ℝ) : (w v).re=r:=by simp [w,z,r,Complex.mul_re]
  have wn (v:ℝ) : w v≠0:=by intro e;have g:=congrArg Complex.re e;rw [wr] at g;dsimp [r] at g;linarith
  have both : Integrable K ∧ Integrable (fun v=>K v*w v):=layer_integrable diff s t xp xl
  obtain ⟨hi,hd⟩:=both
  let F (u v:ℝ):=K v*(u:ℂ)^(w v)
  let D (u v:ℝ):=(K v*w v)*(u:ℂ)^(w v-1)
  have wc : Continuous w:=by dsimp [w,z,vertical];fun_prop
  have fm (u:ℝ) (up:0<u) : AEStronglyMeasurable (F u) volume :=
    hi.aestronglyMeasurable.mul (continuous_const.cpow wc (fun _ => .inl (by simpa using up))).aestronglyMeasurable
  have dm (u:ℝ) (up:0<u) : AEStronglyMeasurable (D u) volume :=
    hd.aestronglyMeasurable.mul (continuous_const.cpow (wc.sub continuous_const) (fun _=>.inl (by simpa using up))).aestronglyMeasurable
  have fn (u v:ℝ) (up:0<u) : ‖F u v‖=‖K v‖*u^r:=by dsimp only [F];rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos up,wr]
  have dn (u v:ℝ) (up:0<u) : ‖D u v‖=‖K v*w v‖*u^(r-1):=by dsimp only [D];rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos up,Complex.sub_re,wr,Complex.one_re]
  let I:=Icc (y/2) (2*y)
  have ip (u:ℝ) (h:u∈I) : 0<u:=(half_pos yp).trans_le h.1
  have iv : I∈𝓝 y:=Icc_mem_nhds (by linarith) (by linarith)
  have ct:ContinuousOn (fun u:ℝ=>u^(r-1)) I:=fun u hu=>(Real.continuousAt_rpow_const _ _ (.inl (ip _ hu).ne')).continuousWithinAt
  obtain ⟨a,_,am⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith : y/2≤2*y)) ct
  have ii:Integrable (F y):=(hi.norm.mul_const (y^r)).mono' (fm y yp) (.of_forall (fun v=>(fn y v yp).le))
  have dr (u v:ℝ) (up:0<u) : HasDerivAt (fun v'=>F v' v) (D u v) u:=by
    have h:=(hasDerivAt_ofReal_cpow_const up.ne' (wn v)).const_mul (K v)
    apply h.congr_deriv
    dsimp only [D];ring
  have h:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) iv
    (Filter.mem_of_superset iv (fun u hu=>fm u (ip u hu))) ii (dm y yp)
    (.of_forall (fun v u hu=>(dn u v (ip u hu)).le.trans (mul_le_mul_of_nonneg_left (am hu) (norm_nonneg _))))
    (hd.norm.mul_const (a^(r-1))) (.of_forall (fun v u hu=>dr u v (ip u hu)))
  have line := h.2.const_mul c
  have eq : hurwitzAngularLayer diff s t=ᶠ[𝓝 y] (fun u=>c*∫v:ℝ,F u v) := (eventually_gt_nhds yp).mono
    (fun _ up=>hurwitz_angular_layer_mellin diff s t xp xl up)
  apply (line.congr_of_eventuallyEq eq).congr_deriv
  apply congrArg (fun q:ℂ=>c*q)
  apply integral_congr_ae;apply Filter.Eventually.of_forall;intro v
  change (K v*w v)*(y:ℂ)^(w v-1)=(K v*(1-2*z v))*(y:ℂ)^(-2*z v)
  rw [show w v-1= -2*z v by dsimp only [w];ring]

end YoungWu
end

-- RadialTransitionMellin
section
open Complex Real MeasureTheory Filter Set Asymptotics
open scoped Topology ComplexConjugate
namespace YoungWu


private noncomputable def stepOne : ℝ→ℂ := (Ioi (1:ℝ)).indicator (fun _=>1)

private theorem cutoff_data {z:ℂ} (zn : z.re<0) :
    MellinConvergent stepOne z ∧ MellinConvergent (fun y:ℝ=>Real.log y • stepOne y) z ∧
    mellin stepOne z= -1/z ∧ mellin (fun y:ℝ=>Real.log y • stepOne y) z=1/z^2 := by
  have localOne : LocallyIntegrableOn stepOne (Ioi 0) :=
    ((locallyIntegrable_const (1:ℂ)).indicator measurableSet_Ioi).locallyIntegrableOn _
  have top : stepOne=O[atTop] (fun y:ℝ=>y^(-(0:ℝ))) := by
    apply IsBigO.of_bound 1; filter_upwards [eventually_gt_atTop (1:ℝ)] with y hy
    simp [stepOne,hy]
  have bot (b:ℝ) : stepOne=O[𝓝[>] 0] (fun y:ℝ=>y^(-b)) := by
    apply IsBigO.of_bound 0
    filter_upwards [(eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))] with y hy
    simp [stepOne,show ¬1<y by linarith]
  have der:=mellin_hasDerivAt_of_isBigO_rpow localOne top zn (bot (z.re-1)) (by linarith)
  have f (u:ℂ) (un : u.re<0) : mellin stepOne u= -1/u := by
    have eq : (fun y:ℝ=>(y:ℂ)^(u-1) • stepOne y)=(Ioi (1:ℝ)).indicator (fun y:ℝ=>(y:ℂ)^(u-1)) := by
      funext y;by_cases h:y∈Ioi (1:ℝ) <;> simp [stepOne,h,smul_eq_mul]
    rw [mellin,eq,integral_indicator measurableSet_Ioi,Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1)),
      integral_Ioi_cpow_of_lt (by simp;linarith) zero_lt_one,sub_add_cancel]
    simp
  have eq : mellin stepOne=ᶠ[𝓝 z] (fun u:ℂ=> -1/u) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (gt_mem_nhds zn)] with u hu using f u hu
  have ne : z≠0 := fun e=>by rw [e] at zn;exact lt_irrefl _ zn
  have dv:=((hasDerivAt_const z (-1:ℂ)).div (hasDerivAt_id z) ne).deriv
  refine ⟨mellinConvergent_of_isBigO_rpow localOne top zn (bot (z.re-1)) (by linarith),der.1,f z zn,?_⟩
  rw [←der.2.deriv,eq.deriv_eq]
  simp

noncomputable def hurwitzRadialTransition (κ:ℕ) (y:ℝ) :=
  hurwitzRadialRemainder κ y+hurwitzRadialConstant κ*stepOne y-(Real.log y:ℂ)*stepOne y

private theorem transition_local (κ:ℕ) : LocallyIntegrableOn (hurwitzRadialTransition κ) (Ioi 0) := by
  have cut:=((locallyIntegrable_const (1:ℂ) (μ:=volume)).indicator (s:=Ioi (1:ℝ)) measurableSet_Ioi).locallyIntegrableOn (Ioi (0:ℝ))
  change LocallyIntegrableOn stepOne (Ioi 0) at cut
  have lc : ContinuousOn (fun y:ℝ=>(Real.log y:ℂ)) (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_of_forall_continuousAt (fun _ h=>(Real.continuousAt_log h.ne')))
  exact (((remainder_cont κ).locallyIntegrableOn measurableSet_Ioi).add
    (cut.continuousOn_mul (continuousOn_const (c:=hurwitzRadialConstant κ)) isOpen_Ioi.isLocallyClosed)).sub
    (cut.continuousOn_mul lc isOpen_Ioi.isLocallyClosed)

private theorem transition_bounds (κ:ℕ) :
    hurwitzRadialTransition κ=O[atTop] (fun y:ℝ=>y^(-(1:ℝ))) ∧
    hurwitzRadialTransition κ=O[𝓝[>] 0] (fun y:ℝ=>y^(-( -(1/4:ℝ)))) := by
  obtain ⟨C,_,hi⟩:=hurwitz_radial_far_derivative κ 1
  obtain ⟨D,_,lo⟩:=hurwitz_radial_near_derivative κ (by norm_num : (0:ℝ)<1/4) (by norm_num)
  constructor
  · apply IsBigO.of_bound C
    filter_upwards [eventually_gt_atTop (1:ℝ)] with y h
    have e : hurwitzRadialTransition κ y=hurwitzRadialIntegral κ y := by simp [hurwitzRadialTransition,stepOne,h,hurwitzRadialRemainder];ring
    rw [e,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h.le) _)];exact (hi h.le).2.1
  · apply IsBigO.of_bound D
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))] with y (h:0<y) hy
    simpa only [hurwitzRadialTransition,stepOne,Set.indicator_of_notMem (show y∉Ioi (1:ℝ) from not_lt.mpr hy.le),
      mul_zero,sub_zero,add_zero,Real.norm_eq_abs,neg_neg,abs_of_nonneg (Real.rpow_nonneg h.le _),hurwitzRadialRemainder] using (lo h).2.1

theorem hurwitz_radial_transition_holomorphic (κ:ℕ) {z:ℂ} (lo : -(1/4)<z.re) (hi : z.re<1) :
    MellinConvergent (hurwitzRadialTransition κ) z ∧
    MellinConvergent (fun y:ℝ=>Real.log y • hurwitzRadialTransition κ y) z ∧
    HasDerivAt (mellin (hurwitzRadialTransition κ))
      (mellin (fun y:ℝ=>Real.log y • hurwitzRadialTransition κ y) z) z := by
  obtain ⟨a,b⟩:=transition_bounds κ
  exact ⟨mellinConvergent_of_isBigO_rpow (transition_local κ) a hi b lo,
    mellin_hasDerivAt_of_isBigO_rpow (transition_local κ) a hi b lo⟩

theorem hurwitz_radial_transition_continuation (κ:ℕ) {z:ℂ} (lo : -(1/2)<z.re) (hi : z.re<0) :
    mellin (hurwitzRadialTransition κ) z=hurwitzRadialKernel κ 1 z-hurwitzRadialConstant κ/z-1/z^2 := by
  obtain ⟨a,b,av,bv⟩:=cutoff_data hi
  have c:=remainder_convergent κ hi lo
  have rr:=hurwitz_radial_remainder_mellin κ (x:= -z.re) (by linarith) (by linarith) z.im
  rw [neg_neg,show vertical z.re z.im=z from Complex.re_add_im z] at rr
  have eq (y:ℝ) : (y:ℂ)^(z-1) • hurwitzRadialTransition κ y=
    ((y:ℂ)^(z-1) • hurwitzRadialRemainder κ y+hurwitzRadialConstant κ*((y:ℂ)^(z-1) • stepOne y))-
    (y:ℂ)^(z-1) • (Real.log y • stepOne y) := by
    simp only [hurwitzRadialTransition,←Complex.coe_smul (Real.log y),smul_eq_mul];ring
  rw [mellin]
  simp_rw [eq]
  have hs : IntegrableOn (fun y:ℝ=>(y:ℂ)^(z-1) • hurwitzRadialRemainder κ y+hurwitzRadialConstant κ*((y:ℂ)^(z-1) • stepOne y)) (Ioi 0):=c.add (a.const_mul _)
  rw [integral_sub hs b,integral_add c (a.const_mul _),integral_const_mul]
  change mellin (hurwitzRadialRemainder κ) z+hurwitzRadialConstant κ*mellin stepOne z-mellin (fun y:ℝ=>Real.log y • stepOne y) z=_
  rw [rr,av,bv];ring

end YoungWu
end

-- TotientMellin
section
open Complex Real MeasureTheory Filter Set Asymptotics
open scoped Topology
namespace YoungWu

private noncomputable def highError : ℝ→ℂ :=
  (Ioi (1:ℝ)).indicator (fun t=>(hurwitzTotientDiscrepancy t:ℂ))

private theorem high_local : LocallyIntegrableOn highError (Ioi (0:ℝ)) := by
  have b : LocallyIntegrableOn (fun t:ℝ=>3+|t|) (Ioi 0) := (by fun_prop : Continuous (fun t:ℝ=>3+|t|)).locallyIntegrable.locallyIntegrableOn _
  apply b.mono ((Complex.measurable_ofReal.comp hurwitz_totient_discrepancy_measurable).indicator measurableSet_Ioi).aestronglyMeasurable
  filter_upwards with t
  by_cases h:t∈Ioi (1:ℝ)
  · rw [Set.indicator_of_mem h,Function.comp_apply,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤3+|t|)]
    exact (hurwitz_totient_large (show 1<t from h).le).trans (by linarith [log_le_self (zero_lt_one.trans (show 1<t from h)).le,le_abs_self t])
  · simp [h]

private theorem high_data {w:ℂ} (wn:w.re<0) :
    MellinConvergent highError w ∧ DifferentiableAt ℂ (mellin highError) w := by
  let a:ℝ:=w.re/2
  have ap : 0 < -a:=by dsimp [a];linarith
  have top : highError=O[atTop] (fun t:ℝ=>t^(-a)):=by
    apply IsBigO.of_bound (3+1/(-a))
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t h
    have e:=log_le_rpow_div (zero_lt_one.trans h).le ap
    have w1:=Real.one_le_rpow h.le ap.le
    simp only [highError,Set.indicator_of_mem (show t∈Ioi (1:ℝ) from h),Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans h).le _)]
    exact (hurwitz_totient_large h.le).trans (by simp only [div_eq_mul_inv] at e ⊢;nlinarith only [e,w1])
  have bot : highError=O[𝓝[>] 0] (fun t:ℝ=>t^(-(w.re-1))) := by
    apply IsBigO.of_bound 0
    filter_upwards [(eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))] with y hy
    simp [highError,show y∉Ioi (1:ℝ) from not_lt.mpr hy.le]
  have hi : w.re<a := by dsimp [a];linarith
  exact ⟨mellinConvergent_of_isBigO_rpow high_local top hi bot (by linarith),
    (mellin_hasDerivAt_of_isBigO_rpow high_local top hi bot (by linarith)).2.differentiableAt⟩

private theorem high_mellin (z:ℂ) :
    mellin highError (-z)=∫ t in Ioi (1:ℝ),(hurwitzTotientDiscrepancy t:ℂ)*(t:ℂ)^(-(z+1)) := by
  have eq (t:ℝ) : (t:ℂ)^(-z-1) • highError t=(Ioi (1:ℝ)).indicator (fun x:ℝ=>(hurwitzTotientDiscrepancy x:ℂ)*(x:ℂ)^(-(z+1))) t := by
    by_cases h:t∈Ioi (1:ℝ) <;> simp [highError,h,smul_eq_mul,neg_add_rev,mul_comm,sub_eq_add_neg,add_comm]
  rw [mellin];simp_rw [eq]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))]

private theorem error_integrable {z:ℂ} (zp:0<z.re) :
    IntegrableOn (fun x:ℝ=>(hurwitzTotientDiscrepancy x:ℂ)*(x:ℂ)^(-(z+1))) (Ioi 1) := by
  have h:=(high_data (w:=-z) (by simpa)).1.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))
  apply h.congr_fun _ measurableSet_Ioi
  intro x hx
  simp [highError,hx,smul_eq_mul,neg_add_rev,mul_comm,sub_eq_add_neg,add_comm]

private theorem right_strip {z:ℂ} (zp:1<z.re) :
    (z-1)*(z*mellin highError (-z))+((6/π^2:ℝ):ℂ)*z=riemannZeta₁ z/riemannZeta (1+z) := by
  let c:ℂ:=((6/π^2:ℝ):ℂ)
  have en (t:ℝ) (hp:0<t) : (hurwitzTotientCount ⌊t⌋₊:ℂ)*(t:ℂ)^(-(z+1))=
      (hurwitzTotientDiscrepancy t:ℂ)*(t:ℂ)^(-(z+1))+c*(t:ℂ)^(-z) := by
    have eq : (t:ℂ)*(t:ℂ)^(-(z+1))=(t:ℂ)^(-z) := by
      calc _ = (t:ℂ)^(1:ℂ)*(t:ℂ)^(-(z+1)) := by rw [Complex.cpow_one]
           _ = _ := by rw [←Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hp.ne')];congr 1;ring
    simp only [hurwitzTotientDiscrepancy,Complex.ofReal_sub,Complex.ofReal_mul]
    dsimp only [c];linear_combination ((6/π^2:ℝ):ℂ)*eq
  have zp' : 0<z.re:=zero_lt_one.trans zp
  have zi : (-z).re< -1 := by simpa
  have h:=hurwitz_totient_count_integral zp
  rw [setIntegral_congr_fun (μ:=volume) (s:=Ioi (1:ℝ)) measurableSet_Ioi (f:=fun t:ℝ=>(hurwitzTotientCount ⌊t⌋₊:ℂ)*(t:ℂ)^(-(z+1))) (fun t (ht:t∈Ioi (1:ℝ))=>en t (zero_lt_one.trans ht)),
    integral_add (error_integrable zp') ((integrableOn_Ioi_cpow_of_lt zi zero_lt_one).const_mul c),
    ←high_mellin,MeasureTheory.integral_const_mul,integral_Ioi_cpow_of_lt zi zero_lt_one] at h
  have no : z≠1:=fun e=>by rw [e] at zp;norm_num at zp
  have zn:riemannZeta (1+z)≠0:=riemannZeta_ne_zero_of_one_lt_re (by simp;linarith)
  have rat : riemannZeta₁ z=(z-1)*riemannZeta z:=by rw [riemannZeta_eq_inv_sub_mul no];field_simp [sub_ne_zero.mpr no]
  rw [rat]
  simp only [Complex.ofReal_one,Complex.one_cpow] at h
  have one : -z+1≠0:=by intro e;apply no;linear_combination -e
  dsimp only [c] at h
  field_simp [zn,one] at h ⊢
  linear_combination (norm:=ring_nf) h

private theorem pole_removed {z:ℂ} (zp:0<z.re) :
    (z-1)*(z*mellin highError (-z))+((6/π^2:ℝ):ℂ)*z=riemannZeta₁ z/riemannZeta (1+z) := by
  let U: Set ℂ:={u|0<u.re}
  let f (u:ℂ):=(u-1)*(u*mellin highError (-u))+((6/π^2:ℝ):ℂ)*u
  let g (u:ℂ):=riemannZeta₁ u/riemannZeta (1+u)
  have op : IsOpen U:=isOpen_lt continuous_const continuous_re
  have mf : AnalyticOnNhd ℂ f U:=by
    apply DifferentiableOn.analyticOnNhd _ op
    intro u (hu:0<u.re)
    have der : DifferentiableAt ℂ (fun u=>mellin highError (-u)) u:= (high_data (w:=-u) (by simpa using hu)).2.comp u differentiableAt_id.neg
    exact (by dsimp [f];fun_prop : DifferentiableAt ℂ f u).differentiableWithinAt
  have mg : AnalyticOnNhd ℂ g U:=by
    intro u (hu:0<u.re)
    have nn : 1+u≠1:=by intro e;have k:=congrArg Complex.re e;simp at k;linarith
    have za:AnalyticAt ℂ riemannZeta (1+u):=differentiableOn_riemannZeta.analyticAt (isOpen_compl_singleton.mem_nhds nn)
    exact (differentiable_riemannZeta₁.analyticAt u).div (za.comp (by fun_prop : AnalyticAt ℂ (fun t:ℂ=>1+t) u))
      (riemannZeta_ne_zero_of_one_lt_re (by simp;linarith))
  have eq : f=ᶠ[𝓝 (2:ℂ)] g :=by
    filter_upwards [(Complex.continuous_re.continuousAt (x:=2)).eventually (lt_mem_nhds (by norm_num : 1<(2:ℂ).re))] with u hu using right_strip hu
  exact mf.eqOn_of_preconnected_of_eventuallyEq mg (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ)∈U by change 0<(2:ℂ).re;norm_num) eq zp

theorem hurwitz_totient_discrepancy_mellin {z:ℂ} (zp:0<z.re) (zl:z.re<1) :
    let F (t:ℝ):=(hurwitzTotientDiscrepancy t:ℂ)*(t:ℂ)^(-(z+1))
    IntegrableOn F (Ioi 0) ∧ z*(∫ t in Ioi (0:ℝ), F t)=riemannZeta z/riemannZeta (1+z) := by
  intro F
  let c:ℂ:=((6/π^2:ℝ):ℂ)
  have zi : -1<(-z).re:=by simp;linarith
  have ne : -z+1≠0:=by intro e;have h:=congrArg Complex.re e;simp at h;linarith
  have no : z≠1:=fun e=>by rw [e] at zl;norm_num at zl
  have form {t:ℝ} (ht:t∈Ioo (0:ℝ) 1) : F t=(-c)*(t:ℂ)^(-z) := by
    have q : (t:ℂ)*(t:ℂ)^(-(z+1))=(t:ℂ)^(-z) := by
      calc _=(t:ℂ)^(1:ℂ)*(t:ℂ)^(-(z+1)):=by rw [Complex.cpow_one]
           _=_:=by rw [←Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.1.ne')];congr 1;ring
    simp only [F,hurwitz_totient_small ht.2,Complex.ofReal_mul,Complex.ofReal_neg,c]
    linear_combination -((6/π^2:ℝ):ℂ)*q
  have low : IntegrableOn F (Ioc (0:ℝ) 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    apply IntegrableOn.congr_fun (f:=fun t:ℝ=>(-c)*(t:ℂ)^(-z)) _ (fun t ht=>(form ht).symm) measurableSet_Ioo
    exact ((intervalIntegral.integrableOn_Ioo_cpow_iff zero_lt_one).2 zi).const_mul (-c)
  have high : IntegrableOn F (Ioi (1:ℝ)):=error_integrable zp
  have lowval : (∫t in Ioc (0:ℝ) 1,F t)=-c/(-z+1) :=by
    rw [integral_Ioc_eq_integral_Ioo,setIntegral_congr_fun (μ:=volume) measurableSet_Ioo (f:=F) (fun t ht=>form ht),
      MeasureTheory.integral_const_mul,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one,
      integral_cpow (Or.inl zi)]
    simp [Complex.zero_cpow ne,div_eq_mul_inv]
  rw [←Ioc_union_Ioi_eq_Ioi (a:=0) (b:=1) zero_le_one]
  refine ⟨low.union high,?_⟩
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi low high,lowval]
  change z*(-c/(-z+1)+(∫t in Ioi (1:ℝ),(hurwitzTotientDiscrepancy t:ℂ)*(t:ℂ)^(-(z+1))))=_
  rw [←high_mellin]
  have d:=pole_removed zp
  have rat : riemannZeta₁ z=(z-1)*riemannZeta z := by rw [riemannZeta_eq_inv_sub_mul no];field_simp [sub_ne_zero.mpr no]
  rw [rat] at d
  change (z-1)*(z*mellin highError (-z))+c*z=_ at d
  have nz:=riemannZeta_ne_zero_of_one_lt_re (s:=1+z) (by simp;linarith)
  field_simp [ne,nz] at d ⊢
  linear_combination (norm:=ring_nf) -d

end YoungWu
end

-- RadialLaurentSlopes
section
open Complex Real Filter Finset
open scoped Topology
namespace YoungWu
open private gamma_coefficient jet_one from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part027SameVariableBoxes

private theorem transition_analytic (κ:ℕ) : AnalyticAt ℂ (mellin (hurwitzRadialTransition κ)) 0 := by
  let U:=Complex.re ⁻¹' Set.Ioo (-(1/4):ℝ) 1
  have op : IsOpen U:=isOpen_Ioo.preimage continuous_re
  apply DifferentiableOn.analyticAt (s:=U) _ (op.mem_nhds (by change -(1/4:ℝ)<(0:ℂ).re ∧ (0:ℂ).re<1;norm_num))
  intro z hz
  exact (hurwitz_radial_transition_holomorphic κ hz.1 hz.2).2.2.differentiableAt.differentiableWithinAt

private theorem transition_germ (κ:ℕ) :
    let M:=mellin (hurwitzRadialTransition κ)
    let u:=hurwitzRadialConstant κ
    (fun z:ℂ=>1+u*z+z^2*M z)=ᶠ[𝓝 0] (fun z=>Complex.exp (hurwitzWuPoleLog (2*z)+z^2+2*hurwitzWuGammaLog κ z)) := by
  intro M u
  have ma : AnalyticAt ℂ M 0:=transition_analytic κ
  have g:=hurwitz_wu_gamma_log_data κ
  have p:=hurwitz_wu_pole_log_data
  have pa : AnalyticAt ℂ (fun z:ℂ=>hurwitzWuPoleLog (2*z)) 0 := p.1.comp_of_eq (by fun_prop) (by ring)
  have ga :=g.1
  apply (AnalyticAt.frequently_eq_iff_eventually_eq (by fun_prop : AnalyticAt ℂ (fun z:ℂ=>1+u*z+z^2*M z) 0)
    (by fun_prop : AnalyticAt ℂ (fun z=>Complex.exp (hurwitzWuPoleLog (2*z)+z^2+2*hurwitzWuGammaLog κ z)) 0)).mp
  have tr : Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[<] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Iio 0)),
      (show ∀ᶠ r:ℝ in 𝓝[<] 0,r<0 from self_mem_nhdsWithin).mono (fun r hr=>(Complex.ofReal_ne_zero.mpr hr.ne))⟩
  have tr2 : Tendsto (fun z:ℂ=>2*z) (𝓝 0) (𝓝 0):= by simpa using tendsto_const_nhds.mul (tendsto_id (x:=𝓝 (0:ℂ)))
  have normal : ∀ᶠ z:ℂ in 𝓝 0,Complex.exp (hurwitzWuPoleLog (2*z)+z^2+2*hurwitzWuGammaLog κ z)=hurwitzRadialNumerator κ 1 z := by
    filter_upwards [tr2.eventually p.2.2.1,g.2.2.1] with z pp gg
    rw [Complex.exp_add,Complex.exp_add,show Complex.exp (2*hurwitzWuGammaLog κ z)=Complex.exp (hurwitzWuGammaLog κ z)^2 by rw [two_mul,Complex.exp_add,pow_two],pp,gg]
    dsimp only [hurwitzRadialNumerator,hurwitzSecondNumerator,Complex.ofReal_one,Complex.one_cpow,mul_one]
    rw [show (1/2:ℂ)+κ+z=1/2+z+κ by ring];simp only [Complex.one_cpow, mul_one];ring
  apply tr.frequently
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds (by norm_num : -(1/2:ℝ)<0)).filter_mono (nhdsWithin_le_nhds (s:=Set.Iio 0)),
    tr.eventually (normal.filter_mono nhdsWithin_le_nhds)] with r (rn:r<0) rl rr
  let z:ℂ:=r
  have ne : z≠0:=Complex.ofReal_ne_zero.mpr rn.ne
  have cont:=hurwitz_radial_transition_continuation κ (z:=z) rl rn
  change M z=_ at cont
  change 1+u*z+z^2*M z=_
  rw [rr,cont,←hurwitz_radial_kernel_regular ne]
  dsimp only [u];field_simp [ne];ring

private theorem exponential_jet {L M : ℂ→ℂ} {u:ℂ}
    (la:AnalyticAt ℂ L 0) (ma:AnalyticAt ℂ M 0) (lz:L 0=0) (du:deriv L 0=u)
    (germ:(fun z:ℂ=>1+u*z+z^2*M z)=ᶠ[𝓝 0] (fun z=>Complex.exp (L z))) :
    u*M 0-deriv M 0=u^3/3-iteratedDeriv 3 L 0/6 := by
  let v (q:ℂ):=1+u*q
  have vdiff : AnalyticAt ℂ v 0 := by dsimp [v];fun_prop
  have zdiff : AnalyticAt ℂ (fun z:ℂ=>z^2) 0:=by fun_prop
  have zprod : AnalyticAt ℂ (fun z:ℂ=>z^2*M z) 0 := zdiff.mul ma
  have vx (n:ℕ) (hn:1<n) : iteratedDeriv n v 0=0 := by
    unfold v;rw [iteratedDeriv_const_add (by omega),iteratedDeriv_const_mul_field,iteratedDeriv_fun_id_zero];simp [show n≠1 by omega]
  have second:=germ.iteratedDeriv_eq 2
  have third:=germ.iteratedDeriv_eq 3
  change iteratedDeriv 2 (fun z=>v z+z^2*M z) 0=iteratedDeriv 2 (Complex.exp ∘ L) 0 at second
  change iteratedDeriv 3 (fun z=>v z+z^2*M z) 0=iteratedDeriv 3 (Complex.exp ∘ L) 0 at third
  rw [iteratedDeriv_fun_add vdiff.contDiffAt zprod.contDiffAt,vx 2 (by decide),iteratedDeriv_fun_mul zdiff.contDiffAt ma.contDiffAt,
    iteratedDeriv_comp_two (by fun_prop) la.contDiffAt] at second
  rw [iteratedDeriv_fun_add vdiff.contDiffAt zprod.contDiffAt,vx 3 (by decide),iteratedDeriv_fun_mul zdiff.contDiffAt ma.contDiffAt,
    iteratedDeriv_comp_three (by fun_prop) la.contDiffAt] at third
  norm_num [sum_range_succ,iteratedDeriv_fun_pow_zero,iteratedDeriv_succ,Complex.deriv_exp,lz,du,Nat.factorial] at second third
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  linear_combination (norm := ring_nf) u*second/2-third/6

theorem hurwitz_radial_transition_laurent (κ:ℕ) :
    let M:=mellin (hurwitzRadialTransition κ)
    hurwitzRadialConstant κ*M 0-deriv M 0=(hurwitzRadialConstant κ)^3/3-
      8*hurwitzWuTaylorCoefficient hurwitzWuPoleLog 3-2*hurwitzWuTaylorCoefficient (hurwitzWuGammaLog κ) 3 := by
  intro M
  let T (z:ℂ):=2*z
  let Q (z:ℂ):=z^2
  let PG:=hurwitzWuPoleLog ∘ T
  let G:=hurwitzWuGammaLog κ
  let L (z:ℂ):=PG z+Q z+2*G z
  have p:=hurwitz_wu_pole_log_data
  have g:=hurwitz_wu_gamma_log_data κ
  have tz : T 0=0:=by simp [T]
  have pa : AnalyticAt ℂ PG 0:=p.1.comp_of_eq (by dsimp [T];fun_prop) tz
  have qa : AnalyticAt ℂ Q 0:=by dsimp [Q];fun_prop
  have ga : AnalyticAt ℂ G 0:=g.1
  have ga2 : AnalyticAt ℂ (fun z=>2*G z) 0 := analyticAt_const.mul ga
  have la : AnalyticAt ℂ L 0:=(pa.add qa).add ga2
  have lz : L 0=0:=by simp [L,PG,T,Q,G,p.2.1,g.2.1]
  have td : HasDerivAt T 2 0 := by simpa only [T,mul_one] using (hasDerivAt_id' (0:ℂ)).const_mul 2
  have dp : HasDerivAt PG (deriv hurwitzWuPoleLog 0*2) 0:=p.1.differentiableAt.hasDerivAt.comp_of_eq 0 td tz.symm
  have dq : HasDerivAt Q 0 0:=by
    change HasDerivAt (fun z:ℂ=>z^2) 0 0
    simpa only [zero_pow (by decide : 2-1≠0),mul_zero] using (hasDerivAt_pow 2 (0:ℂ))
  have du:=(dp.fun_add dq).fun_add (ga.differentiableAt.hasDerivAt.const_mul 2)
  have u : deriv L 0=hurwitzRadialConstant κ:=by
    change deriv (fun z=>PG z+Q z+2*G z) 0=_
    rw [du.deriv,p.2.2.2.1]
    have gg:=gamma_coefficient κ
    rw [jet_one] at gg
    have ur : ((hurwitzRadialConstant κ).re:ℂ)=hurwitzRadialConstant κ := Complex.ext rfl (by simpa using (hurwitz_radial_constant_im κ).symm)
    rw [ur] at gg;dsimp only [G];linear_combination gg
  have qq : iteratedDeriv 3 Q 0=0:=by change iteratedDeriv 3 (·^2) (0:ℂ)=0;norm_num [iteratedDeriv_fun_pow_zero]
  have tk (n:ℕ) (hn:1<n) : iteratedDeriv n T 0=0:=by
    dsimp only [T];rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_id_zero];simp [show n≠1 by omega]
  have pg :=iteratedDeriv_comp_three (f:=T) (g:=hurwitzWuPoleLog) (x:=0) (tz.symm ▸ p.1.contDiffAt) (by dsimp [T];fun_prop)
  rw [tz,td.deriv,tk 2 (by decide),tk 3 (by decide)] at pg
  have dl : iteratedDeriv 3 L 0=8*iteratedDeriv 3 hurwitzWuPoleLog 0+2*iteratedDeriv 3 G 0 := by
    change iteratedDeriv 3 (fun z=>(PG z+Q z)+2*G z) 0=_
    have apq : AnalyticAt ℂ (fun z=>PG z+Q z) 0:=pa.add qa
    rw [iteratedDeriv_fun_add apq.contDiffAt ga2.contDiffAt,iteratedDeriv_fun_add pa.contDiffAt qa.contDiffAt,qq,iteratedDeriv_const_mul_field]
    change iteratedDeriv 3 (hurwitzWuPoleLog ∘ T) 0+0+_=_
    rw [pg];ring
  rw [exponential_jet la (transition_analytic κ) lz u (transition_germ κ),dl]
  dsimp only [hurwitzWuTaylorCoefficient,G]
  norm_num [Nat.factorial];ring

end YoungWu
end

-- SameSlopeArithmetic
section
open Complex Real Filter Finset
open scoped Topology ComplexConjugate
namespace YoungWu
open private real_derivative from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part027SameVariableBoxes

private noncomputable def logMoment (j:ℕ) : ℂ :=
  (-1:ℂ)^j*iteratedDeriv j (fun z:ℂ=>(riemannZeta z)⁻¹) 2

private theorem logMoment_real (j:ℕ) : ((logMoment j).re:ℂ)=logMoment j := by
  let f (z:ℂ):=(riemannZeta z)⁻¹
  have r (n:ℕ) (x:ℝ) : ((iteratedDeriv n f (x:ℂ)).re:ℂ)=iteratedDeriv n f (x:ℂ) := by
    induction n generalizing x with
    | zero => simp only [iteratedDeriv_zero];rw [←Complex.conj_eq_iff_re];simp [f,←riemannZeta_conj]
    | succ n ih => rw [iteratedDeriv_succ];exact real_derivative _ ih x
  have r2 : conj (iteratedDeriv j f 2)=iteratedDeriv j f 2:=Complex.conj_eq_iff_re.mpr (by simpa using r j 2)
  rw [←Complex.conj_eq_iff_re];unfold logMoment;change conj ((-1:ℂ)^j*iteratedDeriv j f 2)=_
  simp [r2];rfl

private theorem pole_cubic :
    hurwitzWuTaylorCoefficient hurwitzWuPoleLog 3=
      (hurwitzStieltjes 2:ℝ)/2+(Real.eulerMascheroniConstant:ℂ)*(hurwitzStieltjes 1:ℝ)+(Real.eulerMascheroniConstant:ℂ)^3/3 := by
  let F (z:ℂ):=riemannZeta₀ (1+z)
  have fa : AnalyticAt ℂ F 0:=(differentiable_riemannZeta₀.analyticAt (1+(0:ℂ))).comp (by fun_prop)
  have g:=hurwitz_wu_pole_log_data
  have e : (Complex.exp ∘ hurwitzWuPoleLog)=ᶠ[𝓝 0] (fun z:ℂ=>1+z*F z):=by
    filter_upwards [g.2.2.1] with z h;simpa [F,riemannZeta₁] using h
  have h:=e.iteratedDeriv_eq 3
  have t : iteratedDeriv 2 F 0=(hurwitzStieltjes 2:ℝ) := by
    dsimp only [F];rw [iteratedDeriv_comp_const_add]
    change iteratedDeriv 2 riemannZeta₀ (1+0)=_
    rw [add_zero];simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hurwitz_stieltjes_two_derivative
  rw [iteratedDeriv_comp_three (by fun_prop) g.1.contDiffAt,iteratedDeriv_const_add (by decide),
    iteratedDeriv_fun_mul (f:=fun z:ℂ=>z) (by fun_prop) fa.contDiffAt] at h
  norm_num [sum_range_succ,iteratedDeriv_fun_id_zero,iteratedDeriv_succ,Complex.deriv_exp,g.2.1,g.2.2.2.1] at h
  have t' : deriv (deriv F) 0=(hurwitzStieltjes 2:ℝ):=by simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using t
  dsimp only [hurwitzWuTaylorCoefficient];norm_num [iteratedDeriv_succ,Nat.factorial]
  rw [t'] at h
  linear_combination (norm:=ring_nf) h/6 - (Real.eulerMascheroniConstant:ℂ)*hurwitz_wu_pole_log_quadratic

private theorem euler_moments :
    let Z:=riemannZeta 2
    let E:=hurwitzWuTaylorCoefficient hurwitzWuEulerLog
    Z*logMoment 0=1 ∧ Z*logMoment 1=E 1 ∧ Z*logMoment 2=(E 1)^2-2*E 2 ∧
      Z*logMoment 3=(E 1)^3-6*E 1*E 2+6*E 3 := by
  intro Z E
  let f (z:ℂ):=(riemannZeta z)⁻¹
  let L (z:ℂ):=-hurwitzWuEulerLog z
  have g:=hurwitz_wu_euler_log_data
  have la : AnalyticAt ℂ L 0:=g.1.neg
  have zn : Z≠0:=riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have ez : (Complex.exp ∘ L)=ᶠ[𝓝 0] (fun z:ℂ=>Z*f (2+z)):=by
    filter_upwards [g.2.2.1] with z h
    simp only [Function.comp_apply,L,Complex.exp_neg,h,f,Z,div_eq_mul_inv,mul_inv_rev,inv_inv]
  have dd (j:ℕ) : iteratedDeriv j (Complex.exp ∘ L) 0=Z*iteratedDeriv j f 2:=by
    simpa only [iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_add,add_zero] using ez.iteratedDeriv_eq j
  have e1:=dd 1
  have e2:=dd 2
  have e3:=dd 3
  have td:=Complex.hasDerivAt_exp (L 0) |>.comp 0 la.differentiableAt.hasDerivAt
  have t2:=iteratedDeriv_comp_two (g:=Complex.exp) (by fun_prop) la.contDiffAt
  have t3:=iteratedDeriv_comp_three (g:=Complex.exp) (by fun_prop) la.contDiffAt
  rw [iteratedDeriv_one,td.deriv] at e1
  rw [t2] at e2
  rw [t3] at e3
  simp only [L,deriv.fun_neg',iteratedDeriv_fun_neg,g.2.1,neg_zero,iteratedDeriv_succ,iteratedDeriv_zero,Complex.deriv_exp,Complex.exp_zero,one_mul] at e1 e2 e3
  dsimp only [logMoment,E,hurwitzWuTaylorCoefficient]
  change _ ∧ Z*((-1)^1*iteratedDeriv 1 f 2)=_ ∧ Z*((-1)^2*iteratedDeriv 2 f 2)=_ ∧ Z*((-1)^3*iteratedDeriv 3 f 2)=_
  norm_num [Nat.factorial,iteratedDeriv_succ,iteratedDeriv_zero,f] at e1 e2 e3 ⊢
  refine ⟨mul_inv_cancel₀ zn,?_,?_,?_⟩
  · linear_combination e1
  · linear_combination -e2
  · linear_combination e3

theorem hurwitz_slope_arithmetic_linear (κ:ℕ) :
    let u:=(hurwitzRadialConstant κ).re
    let γ:=Real.eulerMascheroniConstant
    let η:=hurwitzStieltjes 1
    let θ:=hurwitzStieltjes 2
    hurwitzParityModelCoeffs κ 1=(logMoment 0).re*(2*γ*u^2+2*u*(γ^2-2*η)+2*(θ-2*γ*η))-
      4*(logMoment 1).re*(u^2/2+2*γ*u+γ^2-2*η)+4*(logMoment 2).re*(u+2*γ)-(8/3)*(logMoment 3).re := by
  intro u γ η θ
  let f (j n:ℕ):=(ArithmeticFunction.moebius n:ℝ)/(n:ℝ)^2*(Real.log n)^j
  let a:=2*γ*u^2+2*u*(γ^2-2*η)+2*(θ-2*γ*η)
  let b:=u^2/2+2*γ*u+γ^2-2*η
  let c:=u+2*γ
  have hs (j:ℕ) : HasSum (f j) (logMoment j).re:=hurwitz_moebius_log_moment j
  let F (n:ℕ):=f 0 n*a-4*f 1 n*b+4*f 2 n*c-(8/3)*f 3 n
  have H : HasSum F _:=((((hs 0).mul_right a).sub (((hs 1).mul_left 4).mul_right b)).add (((hs 2).mul_left 4).mul_right c)).sub ((hs 3).mul_left (8/3))
  have h0 : F 0=0:=by simp [F,f]
  have t:=H.summable.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one,h0,zero_add,H.tsum_eq] at t
  apply Eq.trans _ t
  apply tsum_congr;intro n
  dsimp only [hurwitzParityModelCoeffs,hurwitzRayMean,hurwitzRayCoeffTerm,F,f,u,γ,η,θ,a,b,c]
  rw [hurwitz_radial_constant_im,(hurwitz_local_affine_coefficients _ _ _).1]
  norm_num [hurwitzLocalLaurentCoefficients,hurwitz_stieltjes_zero_eq];ring

end YoungWu
end

-- RadialPhysicalMoment
section
open Complex MeasureTheory Set Filter Real
open intervalIntegral
open scoped Topology ComplexConjugate
namespace YoungWu


private theorem numerator_conjugate (κ:ℕ) {y:ℝ} (yp:0<y) (z:ℂ) :
    conj (hurwitzRadialKernel κ y z)=hurwitzRadialKernel κ y (conj z) := by
  have ne:=Complex.ofReal_ne_zero.mpr yp.ne'
  have term : conj ((y:ℂ)^(-z))=(y:ℂ)^(-conj z) := by
    simp only [Complex.cpow_def_of_ne_zero ne,←Complex.exp_conj,map_mul,map_neg,←Complex.ofReal_log yp.le,Complex.conj_ofReal]
  simp only [hurwitzRadialKernel,hurwitzSecondIntegrand,hurwitzSecondNumerator,map_mul,map_add,map_div₀,map_pow,map_ofNat,map_one,map_natCast,
    ←riemannZeta_conj,←Complex.exp_conj,←Complex.Gammaℝ_conj,term]

theorem hurwitz_radial_integral_real (κ:ℕ) {y:ℝ} (yp:0<y) :
    conj (hurwitzRadialIntegral κ y)=hurwitzRadialIntegral κ y := by
  have e (t:ℝ) : conj (hurwitzRadialKernel κ y (vertical 1 t))=hurwitzRadialKernel κ y (vertical 1 (-t)) := by
    rw [numerator_conjugate κ yp];congr 1;unfold vertical;simp
  simp only [hurwitzRadialIntegral,map_mul,map_inv₀,map_ofNat,Complex.conj_ofReal,←integral_conj,e]
  rw [integral_neg_eq_self (fun t=>hurwitzRadialKernel κ y (vertical 1 t))]

private theorem abel_integrable (κ:ℕ) :
    IntegrableOn (hurwitzRayTransitionIntegrand (hurwitzRadialSquareLow κ) (hurwitzRadialSquareHigh κ)) (Ioi 0) := by
  obtain ⟨B,_,dl,dh,sl,sh⟩:=hurwitz_radial_square_branches κ
  let f:=hurwitzRayTransitionIntegrand (hurwitzRadialSquareLow κ) (hurwitzRadialSquareHigh κ)
  have sm (x:ℝ) (hx:x∈Ioc (0:ℝ) 1) : f x=hurwitzRadialSquareLow κ x/x := by simp [f,hurwitzRayTransitionIntegrand,hx,show x∉Ioi (1:ℝ) from not_lt.mpr hx.2]
  have la (x:ℝ) (hx:x∈Ioi (1:ℝ)) : f x=hurwitzRadialSquareHigh κ x/x := by
    simp [f,hurwitzRayTransitionIntegrand,hx,show x∉Ioc (0:ℝ) 1 from (fun h=>not_lt.mpr h.2 hx)]
  change IntegrableOn f (Ioi 0)
  rw [←Ioc_union_Ioi_eq_Ioi zero_le_one]
  apply IntegrableOn.union
  · have cont : ContinuousOn f (Ioc (0:ℝ) 1) := by
      have c : ContinuousOn (fun x=>hurwitzRadialSquareLow κ x/x) (Ioc (0:ℝ) 1) :=
        fun x hx=>((dl x hx).continuousAt.div continuousAt_id hx.1.ne').continuousWithinAt
      exact c.congr sm
    have bound : IntegrableOn (fun x:ℝ=>x^((1/7:ℝ)-1)) (Ioc (0:ℝ) 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo,integrableOn_Ioo_rpow_iff zero_lt_one];norm_num
    apply (bound.const_mul B).mono' (cont.aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    rw [sm _ hx,Real.norm_eq_abs,abs_div,abs_of_pos hx.1,Real.rpow_sub_one hx.1.ne']
    exact (div_le_div_of_nonneg_right (sl x hx).1 hx.1.le).trans_eq (by ring)
  · have cont : ContinuousOn f (Ioi (1:ℝ)) := by
      have c : ContinuousOn (fun x=>hurwitzRadialSquareHigh κ x/x) (Ioi (1:ℝ)) := fun x hx=>
        ((dh x (show x∈Ici (1:ℝ) from (show 1<x from hx).le)).continuousAt.div continuousAt_id (zero_lt_one.trans hx).ne').continuousWithinAt
      exact c.congr la
    have bound:=integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ)< -1) zero_lt_one
    apply (bound.const_mul B).mono' (cont.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have xp:=zero_lt_one.trans (show 1<x from hx)
    rw [la _ hx,Real.norm_eq_abs,abs_div,abs_of_pos xp,Real.rpow_neg xp.le,Real.rpow_two]
    exact (div_le_div_of_nonneg_right (sh x (show 1≤x from (show 1<x from hx).le)).1 xp.le).trans_eq (by ring)

theorem hurwitz_radial_cross_moment (κ:ℕ) :
    let M:=mellin (hurwitzRadialTransition κ)
    (∫ y in Ioi (0:ℝ),hurwitzRadialIntegral κ y*hurwitzRadialRemainder κ y/(y:ℂ))=
      (hurwitzRadialAbelMoment κ 0:ℂ)-hurwitzRadialConstant κ*M 0+deriv M 0 := by
  intro M
  let f:=hurwitzRayTransitionIntegrand (hurwitzRadialSquareLow κ) (hurwitzRadialSquareHigh κ)
  let u:=hurwitzRadialConstant κ
  let B:=hurwitzRadialTransition κ
  have mv:=hurwitz_radial_transition_holomorphic κ (z:=0) (by norm_num) (by norm_num)
  have fi : IntegrableOn (fun y=>(f y:ℂ)) (Ioi (0:ℝ)) := (abel_integrable κ).ofReal
  have comp (a:ℂ) (ar:conj a=a) : ((‖a‖^2:ℝ):ℂ)=a^2 := by rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,ar,pow_two]
  have ur : conj u=u := Complex.conj_eq_iff_im.mpr (hurwitz_radial_constant_im κ)
  have e (y:ℝ) (yp:0<y) :
      hurwitzRadialIntegral κ y*hurwitzRadialRemainder κ y/(y:ℂ)=
        (f y:ℂ)-u*((y:ℂ)^((0:ℂ)-1) • B y)+(y:ℂ)^((0:ℂ)-1) • (Real.log y • B y) := by
    let v:=u-(Real.log y:ℂ)
    have vr : conj v=v := by dsimp [v];rw [map_sub,ur,Complex.conj_ofReal]
    have ar:=hurwitz_radial_integral_real κ yp
    by_cases hi : y≤1
    · have hs : y∈Ioc (0:ℝ) 1:=⟨yp,hi⟩
      have nh : y∉Ioi (1:ℝ):=not_lt.mpr hi
      have fy : f y=(‖hurwitzRadialIntegral κ y‖^2-‖v‖^2)/y := by simp [f,hurwitzRayTransitionIntegrand,hs,nh,hurwitzRadialSquareLow,v,u]
      have by0 : B y=hurwitzRadialIntegral κ y-v := by simp [B,hurwitzRadialTransition,stepOne,nh,hurwitzRadialRemainder,v,u]
      rw [fy,by0,Complex.ofReal_div,Complex.ofReal_sub,comp _ ar,comp _ vr]
      simp only [hurwitzRadialRemainder,zero_sub,Complex.cpow_neg_one,←Complex.coe_smul (Real.log y),smul_eq_mul,u,v];ring
    · have hs : y∉Ioc (0:ℝ) 1:=fun h=>hi h.2
      have hh : y∈Ioi (1:ℝ):=lt_of_not_ge hi
      have fy : f y=‖hurwitzRadialIntegral κ y‖^2/y := by simp [f,hurwitzRayTransitionIntegrand,hs,hh,hurwitzRadialSquareHigh]
      have by0 : B y=hurwitzRadialIntegral κ y := by simp [B,hurwitzRadialTransition,stepOne,hh,hurwitzRadialRemainder];ring
      rw [fy,by0,Complex.ofReal_div,comp _ ar]
      simp only [hurwitzRadialRemainder,zero_sub,Complex.cpow_neg_one,←Complex.coe_smul (Real.log y),smul_eq_mul,u];ring
  have mom : hurwitzRadialAbelMoment κ 0=∫ y in Ioi (0:ℝ),f y := by simp [hurwitzRadialAbelMoment,f]
  have hsub : IntegrableOn (fun y=>(f y:ℂ)-u*((y:ℂ)^((0:ℂ)-1) • B y)) (Ioi (0:ℝ)) := fi.sub (mv.1.const_mul u)
  rw [setIntegral_congr_fun measurableSet_Ioi (f:=fun y:ℝ=>hurwitzRadialIntegral κ y*hurwitzRadialRemainder κ y/(y:ℂ)) (fun y (hy:y∈Ioi (0:ℝ))=>e y hy),integral_add hsub mv.2.1,integral_sub fi (mv.1.const_mul u),MeasureTheory.integral_const_mul,
    integral_complex_ofReal,←mom]
  exact congrArg (fun z:ℂ=>(hurwitzRadialAbelMoment κ 0:ℂ)-u*M 0+z) mv.2.2.deriv.symm

end YoungWu
end

-- SameSlopeCoefficient
section
open Complex Real MeasureTheory
namespace YoungWu

open private parityLinear parity_split gamma_coefficient jet_one jet_two from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part027SameVariableBoxes

private theorem parity_closed (κ:ℕ) :
    let G:=hurwitzWuTaylorCoefficient (hurwitzWuGammaLog κ)
    let P:=hurwitzWuTaylorCoefficient hurwitzWuPoleLog
    let E:=hurwitzWuTaylorCoefficient hurwitzWuEulerLog
    let d:=2*G 1+4*P 1-2*E 1
    parityLinear κ=(d^3/3+4*(P 2-2*E 2)*d-4*P 3-16*E 3-2*G 3)/riemannZeta 2 := by
  intro G P E d
  let F:=hurwitzWuParityMain κ
  have h : parityLinear κ=(8*(F 1-F (-1))-(F 2-F (-2)))/12 := by
    dsimp only [F];rw [parity_split κ 1,parity_split κ (-1),parity_split κ 2,parity_split κ (-2)];ring
  rw [h]
  dsimp only [F,hurwitzWuParityMain,hurwitzWuClosedQuartic,hurwitzWuSourceJet,d,P,E,G];ring

private theorem parity_difference (κ:ℕ) :
    let u:=hurwitzRadialConstant κ
    let G:=hurwitzWuTaylorCoefficient (hurwitzWuGammaLog κ)
    let P:=hurwitzWuTaylorCoefficient hurwitzWuPoleLog
    (riemannZeta 2)*(parityLinear κ-(hurwitzParityModelCoeffs κ 1:ℂ))=
      u^3/3-8*P 3-2*G 3 := by
  intro u G P
  let E:=hurwitzWuTaylorCoefficient hurwitzWuEulerLog
  let γ:ℂ:=Real.eulerMascheroniConstant
  let η:ℂ:=hurwitzStieltjes 1
  let θ:ℂ:=hurwitzStieltjes 2
  let Z:=riemannZeta 2
  have zn : Z≠0:=riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have u0 : ((hurwitzRadialConstant κ).re:ℂ)=u := Complex.ext rfl (by simpa using (hurwitz_radial_constant_im κ).symm)
  have d : 2*G 1+4*P 1-2*E 1=u+2*γ-2*E 1 := by
    have gg:=gamma_coefficient κ
    rw [u0] at gg
    change 2*G 1=u-2*γ at gg
    have p : P 1=γ:=by rw [show P 1=deriv hurwitzWuPoleLog 0 from jet_one _];exact hurwitz_wu_pole_log_data.2.2.2.1
    rw [gg,p];ring
  have p2 : P 2= -η-γ^2/2:=(jet_two _).trans hurwitz_wu_pole_log_quadratic
  have p3 : P 3=θ/2+γ*η+γ^3/3 := pole_cubic
  obtain ⟨m0,m1,m2,m3⟩:=euler_moments
  change Z*logMoment 0=1 at m0
  change Z*logMoment 1=E 1 at m1
  change Z*logMoment 2=(E 1)^2-2*E 2 at m2
  change Z*logMoment 3=(E 1)^3-6*E 1*E 2+6*E 3 at m3
  have phys:=congrArg Complex.ofReal (hurwitz_slope_arithmetic_linear κ)
  push_cast at phys
  rw [logMoment_real 0,logMoment_real 1,logMoment_real 2,logMoment_real 3,u0] at phys
  change (hurwitzParityModelCoeffs κ 1:ℂ)=logMoment 0*(2*γ*u^2+2*u*(γ^2-2*η)+2*(θ-2*γ*η))-
    4*logMoment 1*(u^2/2+2*γ*u+γ^2-2*η)+4*logMoment 2*(u+2*γ)-(8/3)*logMoment 3 at phys
  rw [parity_closed κ,phys]
  change Z*((((2*G 1+4*P 1-2*E 1)^3/3+4*(P 2-2*E 2)*(2*G 1+4*P 1-2*E 1)-4*P 3-16*E 3-2*G 3)/Z)-_)=_
  rw [d,p2,p3,mul_sub,mul_div_cancel₀ _ zn]
  linear_combination (norm:=ring_nf) -(2*γ*u^2+2*u*(γ^2-2*η)+2*(θ-2*γ*η))*m0+
    4*(u^2/2+2*γ*u+γ^2-2*η)*m1-4*(u+2*γ)*m2+(8/3)*m3

private theorem parity_physical (κ:ℕ) {x:ℝ} (xp:0<x) (xl:x<1/2) :
    let r:=(2*(Real.pi:ℂ))⁻¹
    let c:=((6/Real.pi^2:ℝ):ℂ)
    let I:=(∫ t:ℝ,hurwitzRadialKernel κ 1 (vertical x t)*hurwitzRadialKernel κ 1 (-vertical x t))
    (-c)*r*I=parityLinear κ-(hurwitzParityModelCoeffs κ 1:ℂ)-c*(hurwitzRadialAbelMoment κ 0:ℂ) := by
  intro r c I
  have h:=hurwitz_radial_physical_pair κ xp xl
  change r*I=_ at h
  rw [hurwitz_radial_cross_moment κ] at h
  have e:=hurwitz_radial_transition_laurent κ
  have d:=parity_difference κ
  have z : c*riemannZeta 2=1 := by dsimp only [c];rw [riemannZeta_two];push_cast;field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have dz:=congrArg (fun a:ℂ=>c*a) d
  dsimp only at e d dz h
  rw [←mul_assoc,z,one_mul] at dz
  linear_combination (norm:=ring_nf) -c*h+c*e-dz

theorem hurwitz_same_slope_coefficient {x:ℝ} (xp:0<x) (xl:x<1/2) :
    ((6/Real.pi^2:ℝ):ℂ)*(2*(Real.pi:ℂ))⁻¹*(∫ t:ℝ,hurwitzSameSlopeKernel (vertical x t))=
      hurwitzWuCandidateLinear-(hurwitzExactDiagonalCoefficients 1:ℂ) := by
  rw [(hurwitz_same_slope_contour xp xl).2,hurwitz_exact_diagonal_linear,(hurwitz_radial_transition_values 0).1,
    (hurwitz_radial_transition_values 1).1]
  dsimp only [hurwitzWuCandidateLinear,hurwitzDiagonalModelCoeffs]
  push_cast
  have a:=parity_physical 0 xp xl
  have b:=parity_physical 1 xp xl
  dsimp only at a b
  push_cast at a b
  linear_combination (norm:=ring_nf) a/2+b/2

end YoungWu
end

-- AngularContinuum
section
open Complex Real MeasureTheory Set Filter
open scoped Topology
namespace YoungWu


noncomputable def hurwitzAngularContinuum (diff s t:Bool) : ℂ :=
  -(∫ y in Ioi (0:ℝ),(hurwitzTotientDiscrepancy y:ℂ)*deriv (hurwitzAngularLayer diff s t) y)

private noncomputable def contLine (diff s t:Bool) (z:ℂ) :=
  (riemannZeta (2*z-1)/riemannZeta (2*z))*hurwitzAngularLayerKernel diff s t z

theorem hurwitz_angular_continuum_line (diff s t:Bool) {x:ℝ} (xp:1/2<x) (xl:x<1) :
    IntegrableOn (fun y:ℝ=>(hurwitzTotientDiscrepancy y:ℂ)*deriv (hurwitzAngularLayer diff s t) y) (Ioi 0) ∧
    Integrable (fun v=>contLine diff s t (vertical x v)) ∧
    hurwitzAngularContinuum diff s t=(2*(Real.pi:ℂ))⁻¹*∫v:ℝ,contLine diff s t (vertical x v) :=by
  let z:=vertical x
  let Z (v:ℝ):=2*z v-1
  let K (v:ℝ):=hurwitzAngularLayerKernel diff s t (z v)
  let k (v:ℝ):=K v*(1-2*z v)
  let c:ℂ:=(2*(Real.pi:ℂ))⁻¹
  let u (y:ℝ):=(hurwitzTotientDiscrepancy y:ℂ)
  let d (y:ℝ):=y^2
  have ki : Integrable k:=(layer_integrable diff s t xp xl).2
  have zp (v:ℝ) : 0<(Z v).re:=by simp [Z,z,Complex.mul_re];linarith
  have zl (v:ℝ) : (Z v).re<1:=by simp [Z,z,Complex.mul_re];linarith
  have sqr {y:ℝ} (yp:0<y) (q:ℂ) : (d y:ℂ)^(-q)=(y:ℂ)^(-2*q) :=by
    change ((y^2:ℝ):ℂ)^(-q)=_
    rw [pow_two,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg yp.le yp.le,←Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr yp.ne')]
    congr 1;ring
  have i:= (hurwitz_totient_discrepancy_mellin (z:=2*(x:ℂ)-1) (by simp [Complex.mul_re];linarith) (by simp [Complex.mul_re];linarith)).1
  have ui : IntegrableOn (fun y=>u y*(d y:ℂ)^(-(x:ℂ))) (Ioi 0) :=by
    apply IntegrableOn.congr_fun i _ measurableSet_Ioi
    intro y (yp:0<y);dsimp only [u];rw [sqr yp];congr 2;ring
  have hval (v:ℝ) : Z v*(∫ y in Ioi (0:ℝ),u y*(d y:ℂ)^(-z v))=riemannZeta (Z v)/riemannZeta (2*z v) :=by
    have h:=(hurwitz_totient_discrepancy_mellin (zp v) (zl v)).2
    rw [show 1+Z v=2*z v by dsimp only [Z];ring] at h
    apply Eq.trans _ h
    apply congrArg (fun a:ℂ=>Z v*a)
    apply setIntegral_congr_fun measurableSet_Ioi;intro y (yp:0<y)
    dsimp only [u];rw [sqr yp];congr 2;dsimp [Z];ring
  have dr (y:ℝ) (yp:0<y) : deriv (hurwitzAngularLayer diff s t) y=c*∫v:ℝ,k v*(d y:ℂ)^(-z v) :=by
    rw [(hurwitz_angular_layer_derivative diff s t xp xl yp).deriv]
    apply congrArg (fun a:ℂ=>c*a)
    apply integral_congr_ae;exact .of_forall (fun v=>by dsimp only;rw [sqr yp])
  have eqn (v:ℝ) (y:ℝ) (yp:0<y) : ‖(d y:ℂ)^(-z v)‖=‖(d y:ℂ)^(-(x:ℂ))‖ :=by
    have p:0<d y:=sq_pos_of_pos yp
    simp [Complex.norm_cpow_eq_rpow_re_of_pos p,z]
  let M:=∫ y in Ioi (0:ℝ),‖u y*(d y:ℂ)^(-(x:ℂ))‖
  have bd (v:ℝ) : ‖∫ y in Ioi (0:ℝ),u y*(d y:ℂ)^(-z v)‖≤M:=by
    apply (norm_integral_le_integral_norm _).trans_eq
    apply setIntegral_congr_fun measurableSet_Ioi;intro y (yp:0<y);dsimp only;rw [norm_mul,norm_mul,eqn v y yp]
  have val (v:ℝ) : k v*(∫ y in Ioi (0:ℝ),u y*(d y:ℂ)^(-z v))= -contLine diff s t (z v):=by
    change K v*(1-2*z v)*_= -((riemannZeta (Z v)/riemannZeta (2*z v))*K v)
    rw [←hval v];dsimp only [Z];ring
  have vc : Continuous z:=by change Continuous (vertical x);unfold vertical;fun_prop
  have zc : Continuous Z:=(continuous_const.mul vc).sub continuous_const
  have rat : Continuous (fun v=>riemannZeta (Z v)/riemannZeta (2*z v)) :=by
    apply continuous_iff_continuousAt.mpr;intro v
    have n1 : Z v≠1:=fun e=>by have c:=congrArg Complex.re e;have h:=zl v;simp at c;linarith
    have big : 1<(2*z v).re:=by simp [z,Complex.mul_re];linarith
    have n2 : 2*z v≠1:=fun e=>by rw [e] at big;norm_num at big
    have tc : Continuous (fun t=>2*z t):=continuous_const.mul vc
    have a1 : ContinuousAt (fun q:ℝ=>riemannZeta (Z q)) v :=
      (differentiableAt_riemannZeta n1).continuousAt.comp (f:=Z) zc.continuousAt
    have a2 : ContinuousAt (fun q:ℝ=>riemannZeta (2*z q)) v :=
      (differentiableAt_riemannZeta n2).continuousAt.comp (f:=fun q:ℝ=>2*z q) tc.continuousAt
    exact a1.div a2 (riemannZeta_ne_zero_of_one_lt_re big)
  have km : AEStronglyMeasurable K volume:=(layer_integrable diff s t xp xl).1.aestronglyMeasurable
  have sat : Integrable (fun v=>contLine diff s t (z v)):=by
    apply (ki.norm.mul_const M).mono' (rat.aestronglyMeasurable.mul km) (.of_forall ?_)
    intro v
    change ‖contLine diff s t (z v)‖≤‖k v‖*M
    rw [←norm_neg,←val v,norm_mul]
    exact mul_le_mul_of_nonneg_left (bd v) (norm_nonneg _)
  have phys : IntegrableOn (fun y:ℝ=>u y*deriv (hurwitzAngularLayer diff s t) y) (Ioi 0) :=by
    let L:=∫v:ℝ,‖k v‖
    have um : Measurable u:=Complex.measurable_ofReal.comp hurwitz_totient_discrepancy_measurable
    apply (ui.norm.mul_const (‖c‖*L)).mono' (um.aestronglyMeasurable.mul (aestronglyMeasurable_deriv _ _)) ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y (yp:0<y)
    have h := norm_integral_le_of_norm_le (ki.norm.mul_const ‖(d y:ℂ)^(-(x:ℂ))‖) (.of_forall (fun v=>
      (show ‖k v*(d y:ℂ)^(-z v)‖≤‖k v‖*‖(d y:ℂ)^(-(x:ℂ))‖ by rw [norm_mul,eqn v y yp])))
    rw [integral_mul_const] at h
    change ‖u y*deriv (hurwitzAngularLayer diff s t) y‖≤‖u y*(d y:ℂ)^(-(x:ℂ))‖*(‖c‖*L)
    rw [dr y yp];simp only [norm_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (norm_nonneg c)) (norm_nonneg _)).trans_eq (by dsimp only [L];ring)
  refine ⟨phys,sat,?_⟩
  have swap:=hurwitz_mellin_factor_fubini (A:=Ioi (0:ℝ)) measurableSet_Ioi x k u d (by dsimp [d];fun_prop)
    (fun y (yp:0<y)=>sq_pos_of_pos yp) ki ui
  have e (y:ℝ) (yp:y∈Ioi (0:ℝ)) : u y*deriv (hurwitzAngularLayer diff s t) y=c*(u y*(∫v:ℝ,k v*(d y:ℂ)^(-z v))) :=by rw [dr y yp];ring
  change -(∫y in Ioi (0:ℝ),u y*deriv (hurwitzAngularLayer diff s t) y)=_
  rw [setIntegral_congr_fun measurableSet_Ioi e,MeasureTheory.integral_const_mul,swap]
  change -(c*(∫v:ℝ,k v*(∫y in Ioi (0:ℝ),u y*(d y:ℂ)^(-z v))))=_
  simp_rw [val];rw [integral_neg];ring

theorem hurwitz_continuum_physical_slope :
    ((6/Real.pi^2:ℝ):ℂ)*(2*hurwitzAngularContinuum true false false+2*hurwitzAngularContinuum true true true+
      hurwitzAngularContinuum false false true+hurwitzAngularContinuum false true false)=
    hurwitzWuCandidateLinear-(hurwitzExactDiagonalCoefficients 1:ℂ) :=by
  let x:ℝ:=3/4
  let q:ℝ:=1/4
  have xp:1/2<x:=by norm_num [x]
  have xl:x<1:=by norm_num [x]
  have qp:0<q:=by norm_num [q]
  have ql:q<1/2:=by norm_num [q]
  let F (d s t:Bool) (v:ℝ):=contLine d s t (vertical x v)
  have i (d s t:Bool) : Integrable (F d s t):=(hurwitz_angular_continuum_line d s t xp xl).2.1
  have iden (v:ℝ) : 2*F true false false v+2*F true true true v+F false false true v+F false true false v=
      hurwitzSameSlopeKernel (vertical q v) :=by
    let w:=vertical q v
    have xw : vertical x v=w+1/2:=by dsimp only [vertical,x,w,q];push_cast;ring
    have sub : w+1/2-1/2=w:=by ring
    have arg : 1-(w+1/2)=1/2-w:=by ring
    have arg' : 2*(w+1/2)-1=2*w:=by ring
    have arg'' : 2*(w+1/2)=1+2*w:=by ring
    simp only [F,contLine,hurwitzAngularLayerKernel,hurwitzProfileTransform,hurwitzUnitChordBeta,
      Bool.false_eq_true,ite_false,ite_true,hurwitzSameSlopeKernel,xw,sub,arg,arg'',w]
    ring
  rw [←hurwitz_same_slope_coefficient qp ql]
  have integral : (∫v:ℝ,hurwitzSameSlopeKernel (vertical q v))=
      2*(∫ v:ℝ,F true false false v)+2*(∫ v:ℝ,F true true true v)+(∫v:ℝ,F false false true v)+(∫v:ℝ,F false true false v) :=by
    simp_rw [←iden]
    let G (v:ℝ):=2*F true false false v+2*F true true true v
    have gi : Integrable G:=((i true false false).const_mul 2).add ((i true true true).const_mul 2)
    let H (v:ℝ):=G v+F false false true v
    have hi : Integrable H:=gi.add (i false false true)
    change (∫v:ℝ,H v+F false true false v)=_
    rw [integral_add hi (i false true false)]
    dsimp only [H];rw [integral_add gi (i false false true)]
    dsimp only [G]
    rw [
      integral_add ((i true false false).const_mul 2) ((i true true true).const_mul 2),MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul]
  rw [integral]
  have v (d s t:Bool) : hurwitzAngularContinuum d s t=(2*(Real.pi:ℂ))⁻¹*(∫v:ℝ,F d s t v):=(hurwitz_angular_continuum_line d s t xp xl).2.2
  rw [v,v,v,v];ring

end YoungWu
end

-- AngularLayerPrimitive
section
open Complex Real MeasureTheory Set Filter
open scoped Topology
namespace YoungWu

theorem hurwitz_weighted_layer_primitive (f:ℝ→ℂ) {B b:ℝ} (bp:0<b)
    (df:∀{y:ℝ},0<y→DifferentiableAt ℝ f y)
    (h:∀y:ℝ,0<y→‖f y‖≤B*y^(-(1/2):ℝ) ∧ ‖(y:ℂ)*deriv f y‖≤B*y^(-(1/2):ℝ)) :
    IntegrableOn f (Ioc 0 b) ∧ IntegrableOn (fun y:ℝ=>(y:ℂ)*deriv f y) (Ioc 0 b) ∧
    (∫y in Ioc 0 b,f y)+(∫y in Ioc 0 b,(y:ℂ)*deriv f y)=(b:ℂ)*f b :=by
  let g (y:ℝ):=(y:ℂ)*f y
  let v (y:ℝ):=(y:ℂ)*deriv f y
  have r : IntegrableOn (fun y:ℝ=>y^(-(1/2):ℝ)) (Ioc 0 b) :=by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff bp];norm_num
  have fc : ContinuousOn f (Ioc 0 b):=fun y hy=>(df hy.1).continuousAt.continuousWithinAt
  have fi : IntegrableOn f (Ioc 0 b):=(r.const_mul B).mono' (fc.aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono (fun y hy=>(h y hy.1).1))
  have vi : IntegrableOn v (Ioc 0 b):=(r.const_mul B).mono' (Complex.continuous_ofReal.aestronglyMeasurable.mul (aestronglyMeasurable_deriv _ _))
    ((ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono (fun y hy=>(h y hy.1).2))
  have g0:g 0=0:=by simp [g]
  have gg {y:ℝ} (yp:0<y) : HasDerivAt g (f y+v y) y:=by
    have ofr:HasDerivAt (fun w:ℝ=>(w:ℂ)) 1 y:=by simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using! (Complex.ofRealCLM.hasDerivAt (x:=y))
    simpa only [one_mul,v,g,Pi.mul_apply] using! ofr.fun_mul (df yp).hasDerivAt
  have gc:ContinuousOn g (Icc 0 b):=by
    intro y hy
    rcases hy.1.eq_or_lt with hz|yp
    · subst y
      change Tendsto g _ (𝓝 (g 0))
      rw [g0,tendsto_zero_iff_norm_tendsto_zero]
      have major : Tendsto (fun u:ℝ=>B*u^(1/2:ℝ)) (𝓝[Icc 0 b] 0) (𝓝 0) :=by
        have hcont:Continuous (fun u:ℝ=>B*u^(1/2:ℝ)):=continuous_const.mul (Real.continuous_rpow_const (by norm_num))
        have hh:=(hcont.continuousAt (x:=0)).continuousWithinAt (s:=Icc 0 b)
        change Tendsto _ _ (𝓝 (B*(0:ℝ)^(1/2:ℝ))) at hh
        norm_num at hh ⊢
        exact hh
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds major (.of_forall (fun _=>norm_nonneg _))
      filter_upwards [self_mem_nhdsWithin] with y hy
      rcases hy.1.eq_or_lt with hz|yp
      · subst y;simp [g0]
      · rw [show ‖g y‖=y*‖f y‖ by dsimp only [g];rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos yp]]
        apply (mul_le_mul_of_nonneg_left (h y yp).1 yp.le).trans_eq
        rw [mul_left_comm,show (1/2:ℝ)=1 + -(1/2:ℝ) by norm_num,Real.rpow_add yp,Real.rpow_one];norm_num
    · exact (gg yp).continuousAt.continuousWithinAt
  have result:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le bp.le gc (fun y hy=>gg hy.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le bp.le).mpr (fi.add vi))
  rw [intervalIntegral.integral_of_le bp.le,g0,sub_zero] at result
  refine ⟨fi,vi,?_⟩
  rw [←integral_add fi vi];exact result

end YoungWu
end

-- AngularFiniteAbel
section
open Complex Real MeasureTheory Set Filter
open scoped Topology
namespace YoungWu

noncomputable def hurwitzCenteredLayerPrefix (f:ℝ→ℂ) (N:ℕ) : ℂ :=
  (∑n∈Finset.Icc 1 N,f n*((n.totient:ℂ)/n))-
    ((6/Real.pi^2:ℝ):ℂ)*(∫y in Ioc (0:ℝ) N,f y)

theorem hurwitz_centered_layer_abel (f:ℝ→ℂ) {N:ℕ} (np:0<N)
    (df:∀y:ℝ,0<y→DifferentiableAt ℝ f y)
    (vi:IntegrableOn (fun y:ℝ=>(y:ℂ)*deriv f y) (Ioc (0:ℝ) N))
    (di:IntegrableOn (fun y:ℝ=>(hurwitzTotientDiscrepancy y:ℂ)*deriv f y) (Ioc (0:ℝ) N))
    (primitive:(∫y in Ioc (0:ℝ) N,f y)+(∫y in Ioc (0:ℝ) N,(y:ℂ)*deriv f y)=(N:ℂ)*f N) :
    hurwitzCenteredLayerPrefix f N=f N*(hurwitzTotientDiscrepancy N:ℂ)-
      (∫y in Ioc (0:ℝ) N,(hurwitzTotientDiscrepancy y:ℂ)*deriv f y) :=by
  let c (n:ℕ):=(n.totient:ℂ)/n
  let C:ℂ:=((6/Real.pi^2:ℝ):ℂ)
  let D (y:ℝ):=(hurwitzTotientDiscrepancy y:ℂ)
  let Y (y:ℝ):=(y:ℂ)*deriv f y
  let U (y:ℝ):=D y*deriv f y
  let P (y:ℝ):=deriv f y*(∑n∈Finset.Icc 0 ⌊y⌋₊,c n)
  have one : (1:ℝ)≤N:=by exact_mod_cast np
  have sub : Icc (1:ℝ) N⊆Ioc (0:ℝ) N:=fun _ hy=>⟨zero_lt_one.trans_le hy.1,hy.2⟩
  have i : IntegrableOn (deriv f) (Icc (1:ℝ) N):=by
    apply (vi.mono_set sub).norm.mono' (aestronglyMeasurable_deriv _ _) ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with y hy
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hy.1)]
    exact le_mul_of_one_le_left (norm_nonneg _) hy.1
  have sum0 (w:ℕ→ℂ) (w0:w 0=0) (m:ℕ) :
      (∑n∈Finset.Icc 0 m,w n)=∑n∈Finset.Icc 1 m,w n :=by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le m),Finset.sum_cons,w0,zero_add,←Finset.Icc_add_one_left_eq_Ioc,Nat.zero_add]
  have count (m:ℕ) : (∑n∈Finset.Icc 0 m,c n)=(hurwitzTotientCount m:ℂ):=by
    rw [sum0 _ (by simp [c]),hurwitzTotientCount,Complex.ofReal_sum]
    apply Finset.sum_congr rfl;intro n _;simp [c]
  have de (y:ℝ) : D y=(hurwitzTotientCount ⌊y⌋₊:ℂ)-C*(y:ℂ):=by simp only [D,hurwitzTotientDiscrepancy,Complex.ofReal_sub,Complex.ofReal_mul,C]
  have pe (y:ℝ) : P y=U y+C*Y y:=by dsimp only [P,U,Y];rw [count,de];ring
  have pi : IntegrableOn P (Ioc (0:ℝ) N):=by
    apply (di.add (vi.const_mul C)).congr_fun _ measurableSet_Ioc
    intro y _;exact (pe y).symm
  have vanish : (∫y in Ioc (0:ℝ) 1,P y)=0:=by
    rw [integral_Ioc_eq_integral_Ioo]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy;dsimp only [P];rw [Nat.floor_eq_zero.mpr hy.2];simp [c]
  have intervals : (∫y in Ioc (0:ℝ) N,P y)=(∫y in Ioc (1:ℝ) N,P y):=by
    rw [←Ioc_union_Ioc_eq_Ioc zero_le_one one,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (pi.mono_set (Ioc_subset_Ioc_right one)) (pi.mono_set (Ioc_subset_Ioc_left zero_le_one)),vanish,zero_add]
  have packed : (∫y in Ioc (1:ℝ) N,P y)=(∫y in Ioc (0:ℝ) N,U y)+C*(∫y in Ioc (0:ℝ) N,Y y):=by
    rw [←intervals,setIntegral_congr_fun measurableSet_Ioc (fun y _=>pe y),integral_add di (vi.const_mul C),MeasureTheory.integral_const_mul]
  have h:=sum_mul_eq_sub_integral_mul₀' c (by simp [c]) N (fun y hy=>df y (zero_lt_one.trans_le hy.1)) i
  rw [sum0 (fun n:ℕ=>f n*c n) (by simp [c]),count] at h
  change _=f N*(hurwitzTotientCount N:ℂ)-∫y in Ioc (1:ℝ) N,P y at h
  rw [packed] at h
  change (∑n∈Finset.Icc 1 N,f n*c n)-C*_ =f N*D N-∫y in Ioc (0:ℝ) N,U y
  rw [h,de,Nat.floor_natCast]
  change _+(∫y in Ioc (0:ℝ) N,Y y)=_ at primitive
  linear_combination -C*primitive

end YoungWu
end

-- OppositeHaarSmooth
section
open Real MeasureTheory Set Finset
open scoped Classical
namespace YoungWu

private theorem count0 (m:ℕ):
    (∑n∈Finset.Icc 0 m,(n.totient:ℂ)/n)=(hurwitzTotientCount m:ℂ):=by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le m),sum_cons,←Finset.Icc_add_one_left_eq_Ioc,Nat.zero_add,
    hurwitzTotientCount,Complex.ofReal_sum];simp

theorem hurwitz_smooth_primitive_orbit {u v M:ℝ} (u1:1≤u) (uv:u≤v) (f:ℝ→ℂ)
    (df:∀x∈Set.Icc u v,DifferentiableAt ℝ f x) (m:∀x∈Set.Icc u v,‖deriv f x‖≤M) :
    ‖(∑n∈Finset.Ioc ⌊u⌋₊ ⌊v⌋₊,f n*((n.totient:ℂ)/n))-((6/π^2:ℝ):ℂ)*(∫x in u..v,f x)‖ ≤
      (3+log v)*(‖f u‖+‖f v‖+M*(v-u)) :=by
  let C:ℂ:=((6/π^2:ℝ):ℂ);let D:=fun x:ℝ=>(hurwitzTotientDiscrepancy x:ℂ)
  let Y:=fun x:ℝ=>deriv f x*(x:ℂ)
  let U:=fun x:ℝ=>deriv f x*D x
  let V:=3+log v
  have m0:0≤M:=(norm_nonneg _).trans (m u ⟨le_rfl,uv⟩)
  have vp:0≤V:=by dsimp only [V];linarith only [log_nonneg (u1.trans uv)]
  have bd (x:ℝ) (hx:x∈Set.Icc u v):‖D x‖≤V:=by
    change ‖(hurwitzTotientDiscrepancy x:ℂ)‖≤_
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (hurwitz_totient_large (u1.trans hx.1)).trans (by dsimp [V];linarith only [log_le_log (zero_lt_one.trans_le (u1.trans hx.1)) hx.2])
  have di:IntegrableOn (deriv f) (Set.Icc u v):=by
    apply (integrableOn_const (measure_Icc_lt_top (μ:=volume) (a:=u) (b:=v)).ne (C:=(M:ℝ))).mono' (aestronglyMeasurable_deriv _ _)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with z hz
    exact m z hz
  have ic:Set.Ioc u v ⊆ Set.Icc u v:=fun _ hz=>⟨hz.1.le,hz.2⟩
  have ui:IntegrableOn U (Set.Ioc u v):=by
    apply (integrableOn_const (measure_Ioc_lt_top (μ:=volume) (a:=u) (b:=v)).ne (C:=(M*V:ℝ))).mono' ((aestronglyMeasurable_deriv _ _).mul
      (Complex.measurable_ofReal.comp hurwitz_totient_discrepancy_measurable).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with z hz
    change ‖deriv f z*D z‖≤_
    rw [norm_mul]
    exact mul_le_mul (m z (ic hz)) (bd z (ic hz)) (norm_nonneg _) m0
  have yi:IntegrableOn Y (Set.Ioc u v):=by
    apply (integrableOn_const (measure_Ioc_lt_top (μ:=volume) (a:=u) (b:=v)).ne (C:=(M*v:ℝ))).mono' ((aestronglyMeasurable_deriv _ _).mul Complex.continuous_ofReal.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with z hz
    change ‖deriv f z*(z:ℂ)‖≤_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ((zero_le_one.trans u1).trans hz.1.le)]
    exact mul_le_mul (m z (ic hz)) hz.2 ((zero_le_one.trans u1).trans hz.1.le) m0
  have uq:Set.uIcc u v=Set.Icc u v:=Set.uIcc_of_le uv
  have ip:=intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (u:=f) (v:=fun x:ℝ=>(x:ℂ))
    (u':=deriv f) (v':=fun _=>(1:ℂ)) (a:=u) (b:=v)
    (by rw [uq];exact fun x hx=>(df x hx).continuousAt.continuousWithinAt)
    Complex.continuous_ofReal.continuousOn
    (fun x hx=>(df x (by simpa only [min_eq_left uv,max_eq_right uv] using (show _∈Set.Icc (min u v) (max u v) from ⟨hx.1.le,hx.2.le⟩))).hasDerivAt)
    (fun x _=>by simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using! Complex.ofRealCLM.hasDerivAt (x:=x))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le uv).mpr (di.mono_set ic)) intervalIntegrable_const
  simp only [mul_one,intervalIntegral.integral_of_le uv] at ip
  have cnt (x:ℝ):(hurwitzTotientCount ⌊x⌋₊:ℂ)=D x+C*(x:ℂ):=by
    dsimp only [D,C,hurwitzTotientDiscrepancy];push_cast;ring
  have P:=sum_mul_eq_sub_sub_integral_mul (fun n:ℕ=>(n.totient:ℂ)/n) (zero_le_one.trans u1) uv df di
  simp_rw [count0,cnt] at P
  have pe (x:ℝ):deriv f x*(D x+C*(x:ℂ))=U x+C*Y x:=by dsimp only [Y,U];ring
  simp_rw [pe] at P
  rw [integral_add ui (yi.const_mul C),MeasureTheory.integral_const_mul] at P
  have e:(∑n∈Finset.Ioc ⌊u⌋₊ ⌊v⌋₊,f n*((n.totient:ℂ)/n))-C*(∫x in u..v,f x)=
      f v*D v-f u*D u-(∫x in Set.Ioc u v,U x):=by
    rw [intervalIntegral.integral_of_le uv,P,ip];dsimp only [Y];ring
  change ‖_ - C*(∫ x in u..v,f x)‖≤_
  rw [e]
  have ir:‖∫x in Set.Ioc u v,U x‖≤(M*V)*(v-u):=by
    rw [←Real.volume_real_Ioc_of_le uv]
    apply norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top (μ:=volume))
    intro x hx;dsimp only [U];rw [norm_mul]
    exact mul_le_mul (m x (ic hx)) (bd x (ic hx)) (norm_nonneg _) m0
  apply (norm_sub_le ..).trans ((add_le_add (norm_sub_le ..) ir).trans _)
  rw [norm_mul,norm_mul]
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (bd v ⟨uv,le_rfl⟩) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (bd u ⟨le_rfl,uv⟩) (norm_nonneg _))) le_rfl).trans_eq
  dsimp only [V];ring

end YoungWu
end

-- AngularRatioIntegral
section
open Complex Real MeasureTheory Set
namespace YoungWu


theorem hurwitz_fixed_ratio_convolution (s t:Bool) {a b:ℝ} (ap:0<a) :
    (∫ r in Ioi (0:ℝ),hurwitzNormalizedSignedProfile s (a/r)*
      hurwitzNormalizedSignedProfile t (b*r)/(r:ℂ))=hurwitzAngularRadialConvolution s t (a*b) :=by
  let f (v:ℝ):=hurwitzNormalizedSignedProfile s v*hurwitzNormalizedSignedProfile t (a*b/v)
  have base (g:ℝ→ℂ) : mellin g 0=∫v in Ioi (0:ℝ),g v/(v:ℂ) :=by
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    simp only [zero_sub,Complex.cpow_neg_one,smul_eq_mul,div_eq_mul_inv,mul_comm]
  calc
    _=mellin (fun r:ℝ=>f (a*r⁻¹)) 0:=by
      rw [base]
      apply setIntegral_congr_fun measurableSet_Ioi;intro r (rp:0<r)
      dsimp only [f]
      rw [show a*b/(a*r⁻¹)=b*r by field_simp [ap.ne',rp.ne']]
      simp only [div_eq_mul_inv]
    _=mellin f 0:=by
      change mellin (fun r:ℝ=>(fun u=>f (a*u)) r⁻¹) 0=_
      rw [mellin_comp_inv (fun u=>f (a*u)) 0,neg_zero,mellin_comp_mul_left _ _ ap,neg_zero,Complex.cpow_zero,one_smul]
    _=_:=by
      rw [base,hurwitzAngularRadialConvolution]
      apply setIntegral_congr_fun measurableSet_Ioi;intro y _
      dsimp only [f];ring

theorem hurwitz_layer_ratio_integral (diff s t:Bool) {y:ℝ} (yp:0<y) :
    hurwitzAngularLayer diff s t y=(y:ℂ)*∫ a in hurwitzUnitChordDomain diff,∫r in Ioi (0:ℝ),
      hurwitzNormalizedSignedProfile s (y*a/r)*
      hurwitzNormalizedSignedProfile t (y*(if diff then 1+a else 1-a)*r)/(r:ℂ) :=by
  unfold hurwitzAngularLayer
  apply congrArg (fun v:ℂ=>(y:ℂ)*v)
  apply setIntegral_congr_fun (chord_domain diff)
  intro a ha
  have ap:0<a:=by cases diff <;> first | exact ha.1 | exact ha
  dsimp only
  rw [hurwitz_fixed_ratio_convolution s t (b:=y*(if diff then 1+a else 1-a)) (mul_pos yp ap)]
  apply congrArg (hurwitzAngularRadialConvolution s t)
  unfold hurwitzUnitChordProduct
  ring

end YoungWu
end

-- AngularPhysicalLimit
section
open Complex Real MeasureTheory Set Filter
open scoped Topology
namespace YoungWu

theorem hurwitz_layer_boundary_vanish {f:ℝ→ℂ} {B:ℝ} (b0:0≤B)
    (bound:∀y:ℝ,1≤y→‖f y‖≤B*y^(-(1/2):ℝ)) :
    Tendsto (fun n:ℕ=>f n*(hurwitzTotientDiscrepancy n:ℂ)) atTop (𝓝 0) :=by
  have main : Tendsto (fun y:ℝ=>7*B*y^(-(1/4):ℝ)) atTop (𝓝 0) :=by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).const_mul (7*B)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (main.comp tendsto_natCast_atTop_atTop) (.of_forall (fun _=>norm_nonneg _))
  filter_upwards [eventually_ge_atTop 1] with n hn
  let y:ℝ:=n
  have hy:1≤y:=by dsimp only [y];exact_mod_cast hn
  have yp:0<y:=zero_lt_one.trans_le hy
  have a:=Real.log_le_rpow_div yp.le (by norm_num : 0<(1/4:ℝ))
  have unit:1≤y^(1/4:ℝ):=Real.one_le_rpow hy (by norm_num)
  have up:|hurwitzTotientDiscrepancy y|≤7*y^(1/4:ℝ):=(hurwitz_totient_large hy).trans (by linarith)
  change ‖f y*(hurwitzTotientDiscrepancy y:ℂ)‖≤7*B*y^(-(1/4):ℝ)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul (bound y hy) up (abs_nonneg _) (mul_nonneg b0 (Real.rpow_nonneg yp.le _))).trans_eq
  rw [show B*y^(-(1/2):ℝ)*(7*y^(1/4:ℝ))=7*B*(y^(-(1/2):ℝ)*y^(1/4:ℝ)) by ring,←Real.rpow_add yp];norm_num

end YoungWu
end

-- AspectSliceDef
section
open MeasureTheory
namespace YoungWu

noncomputable def hurwitzAspectSlice (diff s t : Bool) (R y : ℝ) : ℂ :=
  (y:ℂ)*∫a in hurwitzUnitChordDomain diff,
    hurwitzNormalizedSignedProfile s (y*a/R)*
      hurwitzNormalizedSignedProfile t (y*(if diff then 1+a else 1-a)*R)

end YoungWu
end
