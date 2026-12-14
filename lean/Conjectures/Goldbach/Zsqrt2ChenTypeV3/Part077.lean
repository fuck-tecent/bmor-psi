import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part057
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part062
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part061
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part033
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

section
namespace RootTwoDot.HinzMitsuiPerronSlope
open Complex Real Filter Asymptotics
open HinzWeightedDiskData HinzFiniteHolomorphicGrowth HinzPrincipalComplexSlope
  HinzGoldenSlope HinzMitsuiRealQuadraticStrip HinzVaughan HinzMitsuiAngle HinzMitsuiShifted
  HinzMitsuiFiniteContinuation HinzAbelContinuation
open HinzMitsuiPrincipalDeletion
open scoped Topology




set_option maxHeartbeats 1200000 in
theorem principal_angular_perron_polylog {r s B : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hB : 0≤B) :
    ∃ k K : ℝ, 0<k ∧ 0<K ∧
      ∀ (L : ℝ), 1≤L → ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
        (Nat.card (GI⧸Q):ℝ)≤L^B →
        ∀ j : ℤ, j≠0 → |(j:ℝ)|≤L^B →
          (1 : MulChar (GI⧸Q) ℂ) (Ideal.Quotient.mk Q (periodUnit:GI))*wave j 1=1 →
        ∀ x y : ℝ, 1-k/Real.sqrt L≤x → x≤1+1/L → |y|≤Real.exp (Real.sqrt L) →
          ‖logDeriv (removedAngular ht hn hr j Q) ((x:ℂ)+I*(y:ℂ))‖≤K*L := by
  obtain ⟨k,K,hk,hK,h⟩ := principal_angular_perron_polylog_holomorphic ht hn hr hB
  refine ⟨k,K,hk,hK,?_⟩
  intro L hL Q _ hQ hm j hj hj' hCompat x y hx hx' hy
  exact (h L hL Q hQ hm j hj hj' hCompat x y hx hx' hy).2.2

end RootTwoDot.HinzMitsuiPerronSlope

end

section
namespace RootTwoDot.HinzMitsuiPerronSlope
open Complex Set HinzMitsuiAngle HinzMitsuiShifted HinzVaughan HinzAbelContinuation
open HinzMitsuiAngularContinuation HinzMitsuiPrincipalDeletion HinzGoldenSlope HinzMitsuiNormGrouping
open scoped Classical

theorem wave_int_at_one (k : ℤ) : wave (k:ℝ) 1=1 := by
  have hzero : (1:ℂ)*wave 0 1=1 := by simp [wave]
  have h := (compatible_iff_integer_shift hzero (k:ℝ)).mpr ⟨k,by simp⟩
  simpa only [one_mul] using h

theorem principal_integer_period (Q : Ideal GI) (k : ℤ) :
    (1 : MulChar (GI⧸Q) ℂ) (Ideal.Quotient.mk Q (periodUnit:GI))*wave k 1=1 := by
  rw [MulChar.one_apply (periodUnit.isUnit.map (Ideal.Quotient.mk Q)),wave_int_at_one,one_mul]

theorem removedAngular_top_eq {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) :
    removedAngular ht hn hr k (⊤ : Ideal GI)=continued (centeredCoeff ht hn hr k) := by
  have hbad : badHeight (⊤:Ideal GI)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro P hP
    have hDiv := (mem_badHeight (top_ne_bot : (⊤ : Ideal GI)≠⊥)).mp hP
    have he : fromHeight P=⊤ := le_antisymm le_top (Ideal.dvd_iff_le.mp hDiv)
    exact (fromHeight_prime P).not_isUnit (Ideal.isUnit_iff.mpr he)
  ext1 z
  simp [removedAngular,hbad]



theorem unit_integer_perron_polylog {r s B : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hB : 0≤B) :
    ∃ k K : ℝ, 0<k ∧ 0<K ∧
      ∀ L : ℝ, 1≤L → ∀ j : ℤ, j≠0 → |(j:ℝ)|≤L^B →
        ∀ x y : ℝ, 1-k/Real.sqrt L≤x → x≤1+1/L → |y|≤Real.exp (Real.sqrt L) →
          ‖logDeriv (continued (centeredCoeff ht hn hr j)) ((x:ℂ)+I*(y:ℂ))‖≤K*L := by
  obtain ⟨k,K,hk,hK,h⟩ := principal_angular_perron_polylog ht hn hr hB
  refine ⟨k,K,hk,hK,?_⟩
  intro L hL j hj hj' x y hx hx' hy
  have hm : (Nat.card (GI⧸(⊤ : Ideal GI)):ℝ)≤L^B := by
    rw [show Nat.card (GI⧸(⊤ : Ideal GI))=1 from Nat.card_unique,Nat.cast_one]
    exact Real.one_le_rpow hL hB
  have hB := h L hL (⊤ : Ideal GI) top_ne_bot hm j hj hj'
    (principal_integer_period (⊤ : Ideal GI) j) x y hx hx' hy
  rwa [removedAngular_top_eq ht hn hr j] at hB

end RootTwoDot.HinzMitsuiPerronSlope

end

section
namespace RootTwoDot.HinzMitsuiUnitPrimePerron
open Complex Set Filter HinzVaughan HinzAbelContinuation HinzMitsuiNormGrouping
  HinzMitsuiPerronSlope HinzPrincipalComplexSlope HinzMitsuiAngle HinzMitsuiShifted
  HinzGoldenEuler HinzGoldenEulerBoundary HinzGoldenSlope HinzAngularMangoldt HinzAngularIdealPNT
  HinzAngularPrimeSum HinzMitsuiAngularSeries HinzMitsuiPrincipalDeletion
  HinzPerronUnsmoothing HinzPerronUnsmoothRate HinzPerronCutoff HinzPerronRectangle
open scoped Topology



set_option maxHeartbeats 1200000 in
theorem unit_integer_perron_polylog_holomorphic {r s B : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hB : 0≤B) :
    ∃ k K : ℝ, 0<k ∧ 0<K ∧
      ∀ L : ℝ, 1≤L → ∀ j : ℤ, j≠0 → |(j:ℝ)|≤L^B →
        ∀ x y : ℝ, 1-k/Real.sqrt L≤x → x≤1+1/L → |y|≤Real.exp (Real.sqrt L) →
          continued (centeredCoeff ht hn hr j) ((x:ℂ)+I*(y:ℂ))≠0 ∧
          DifferentiableAt ℂ (logDeriv (continued (centeredCoeff ht hn hr j))) ((x:ℂ)+I*(y:ℂ)) ∧
          ‖logDeriv (continued (centeredCoeff ht hn hr j)) ((x:ℂ)+I*(y:ℂ))‖≤K*L := by
  obtain ⟨k,K,hk,hK,h⟩ := principal_angular_perron_polylog_holomorphic ht hn hr hB
  refine ⟨k,K,hk,hK,?_⟩
  intro L hL j hj hj' x y hx hx' hy
  have hm : (Nat.card (GI⧸(⊤ : Ideal GI)):ℝ)≤L^B := by
    rw [show Nat.card (GI⧸(⊤ : Ideal GI))=1 from Nat.card_unique,Nat.cast_one]
    exact Real.one_le_rpow hL hB
  have hR := h L hL (⊤ : Ideal GI) top_ne_bot hm j hj hj'
    (principal_integer_period (⊤ : Ideal GI) j) x y hx hx' hy
  rwa [removedAngular_top_eq ht hn hr j] at hR



set_option maxHeartbeats 1200000 in
theorem unit_integer_mangoldt_identity {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    {j : ℤ} (hj : j≠0) {z : ℂ} (hz : 1<z.re) :
    -logDeriv (continued (centeredCoeff ht hn hr j)) z =
      LSeries (twistedCoeff (W ht hn hr j)) z := by
  have hU : IsOpen {z : ℂ | 1<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have he : continued (centeredCoeff ht hn hr j) =ᶠ[𝓝 z] angularL ht hn hr j := by
    filter_upwards [hU.mem_nhds (show z∈{z : ℂ | 1<z.re} from hz)] with w hw
    rw [nonzero_mode_agrees ht hn hr j hj hw, angularL, angularCoeff_tsum_eq ht hn hr j w hw]
  exact (congrArg Neg.neg (logDeriv_congr_nhds he).eq_of_nhds).trans (angular_mangoldt_LSeries ht hn hr j hz)



set_option maxHeartbeats 1200000 in
theorem unit_integer_mangoldt_rate {r s B : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hB : 0≤B) :
    ∃ k C : ℝ, 0<k ∧ 0<C ∧ ∀ x : ℝ, 1≤x → 1≤Real.log x →
      ∀ j : ℤ, j≠0 → |(j:ℝ)|≤(Real.log x)^B →
        ‖∑ q∈HinzDivisorMoment.bounded x,idealTwist ht hn hr j q‖≤
          C*(x*Real.log x*Real.exp (-k*Real.sqrt (Real.log x))) := by
  obtain ⟨k₀,K,hk₀,hK,hband⟩ := unit_integer_perron_polylog_holomorphic ht hn hr hB
  let k := min k₀ (1/8)
  let E := |principalError r s 0|
  let D := (4*K*kernelMass+16*K*Real.exp 1+2*Real.exp 1*(1+E))/(2*Real.pi)
  have hk : 0<k := lt_min hk₀ (by norm_num)
  have hk1 : k≤1/8 := min_le_right _ _
  have hk2 : k≤k₀ := min_le_left _ _
  have hD : 0≤D := by unfold D E; positivity [kernelMass_nonneg]
  refine ⟨k/4,9*D+8,by positivity,by positivity,?_⟩
  intro x hx hL j hj hj'
  let a := twistedCoeff (W ht hn hr j)
  let G := fun z=>-logDeriv (continued (centeredCoeff ht hn hr j)) z
  have ha := twistedCoeff_le (fun p=>(Wnorm ht hn hr j p).le)
  have h0 : a 0=0 := norm_le_zero_iff.mp (by
    have hh := ha 0
    rw [HinzIdealMertens.mangoldtCoeff_zero] at hh
    exact hh)
  rw [←twistedCoeff_prefix_eq ht hn hr j (zero_le_one.trans hx)]
  change ‖dirichletPrefix a x‖≤_
  apply prefix_rate ha hx hL hk.le hk1 hD
  intro y hy
  have hy1 : 1≤y := hx.trans hy.1
  have hlog : Real.log x≤Real.log y := Real.log_le_log (by linarith) hy.1
  have hLy : 1≤Real.log y := hL.trans hlog
  have hpow : (Real.log x)^B≤(Real.log y)^B :=
    Real.rpow_le_rpow (by linarith) hlog hB
  have hf z (hz : z∈box (1-k/Real.sqrt (Real.log y)) (1+1/Real.log y)
      (Real.exp (Real.sqrt (Real.log y)))) : DifferentiableAt ℂ G z ∧ ‖G z‖≤K*Real.log y := by
    have hS : 0<Real.sqrt (Real.log y) := by positivity
    have hre : 1-k₀/Real.sqrt (Real.log y)≤z.re :=
      (sub_le_sub_left (div_le_div_of_nonneg_right hk2 hS.le) 1).trans hz.1.1
    have him := abs_le.mpr hz.2
    have he : (z.re:ℂ)+I*(z.im:ℂ)=z := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    obtain ⟨_,hDiff,hNorm⟩ := hband (Real.log y) hLy j hj (hj'.trans hpow) z.re z.im hre hz.1.2 him
    rw [he] at hDiff hNorm
    exact ⟨hDiff.neg,by simpa [G] using hNorm⟩
  exact cutoff_smoothed ht hn hr hy1 hLy hk.le hk1 hK.le h0 ha
    (fun z hz => (hf z hz).1.differentiableWithinAt) (fun z hz => (hf z hz).2)
    (fun _ hz=>unit_integer_mangoldt_identity ht hn hr hj hz)



set_option maxHeartbeats 1200000 in
theorem unit_integer_theta_rate {r s B : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hB : 0≤B) :
    ∃ k C : ℝ, 0<k ∧ 0<C ∧ ∀ x : ℝ, 1≤x → 1≤Real.log x →
      ∀ j : ℤ, j≠0 → |(j:ℝ)|≤(Real.log x)^B →
        ‖thetaTwist ht hn hr j x‖≤C*(x*Real.log x*Real.exp (-k*Real.sqrt (Real.log x))) := by
  obtain ⟨k₀,C,hk₀,hC,hcount⟩ := unit_integer_mangoldt_rate ht hn hr hB
  let k := min k₀ (1/2)
  have hk : 0<k := lt_min hk₀ (by norm_num)
  have hkk : k≤k₀ := min_le_left _ _
  have hk2 : k≤1/2 := min_le_right _ _
  refine ⟨k,C+4,hk,by positivity,?_⟩
  intro x hx hL j hj hj'
  let L := Real.log x
  let S := Real.sqrt L
  let U := Real.exp (-k*S)
  have hx0 : 0<x := by linarith
  have hL0 : 0≤L := by dsimp [L]; linarith
  have hS1 : 1≤S := Real.one_le_sqrt.mpr hL
  have hS2 : S^2=L := Real.sq_sqrt hL0
  have hSL : S≤L := by nlinarith [mul_nonneg (show 0≤S-1 by linarith) (show 0≤S by linarith)]
  have hp := hcount x hx hL j hj hj'
  have hp' : ‖∑ q∈HinzDivisorMoment.bounded x,idealTwist ht hn hr j q‖≤C*(x*L*U) := hp.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr hkk) (show 0≤S by linarith)])) (by positivity)) hC.le)
  have hR : Real.sqrt x≤x*U := by
    have h := Real.exp_le_exp.mpr (show (1/2:ℝ)*L≤L+(-k*S) by
      have h' := mul_le_mul_of_nonneg_right hk2 (show 0≤S by linarith)
      linarith)
    rw [Real.exp_add,show Real.exp L=x from Real.exp_log hx0] at h
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx0]
    change Real.exp (L*(1/2))≤x*U; rw [mul_comm L]; exact h
  have hP := twist_prime_power_error ht hn hr j hx
  have hE : (3*Real.sqrt x+1)*Real.log x≤4*(x*L*U) := by
    have h1 : 1≤Real.sqrt x := Real.one_le_sqrt.mpr hx
    calc
      _ ≤ (4*(x*U))*L := mul_le_mul_of_nonneg_right (by linarith) hL0
      _ = _ := by ring
  let A := ∑ q∈HinzDivisorMoment.bounded x,idealTwist ht hn hr j q
  calc
    ‖thetaTwist ht hn hr j x‖ = ‖A-(A-thetaTwist ht hn hr j x)‖ := by congr 1; ring
    _ ≤ ‖A‖+‖A-thetaTwist ht hn hr j x‖ := norm_sub_le _ _
    _ ≤ _ := (add_le_add hp' (hP.trans hE)).trans_eq (by ring)

end RootTwoDot.HinzMitsuiUnitPrimePerron

end

section
namespace RootTwoDot.HinzMitsuiUnitPrimePerron
open Filter HinzAngularPrimeSum HinzMitsuiPerronSlope



theorem unit_integer_theta_decay {r s B : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hr : 1<r) (hB : 0≤B) :
    ∃ k : ℝ, 0<k ∧ ∀ᶠ x : ℝ in atTop,
      ∀ j : ℤ, j≠0 → |(j:ℝ)|≤(Real.log x)^B →
        ‖thetaTwist ht hn hr j x‖≤x*Real.exp (-k*Real.sqrt (Real.log x)) := by
  obtain ⟨k,C,hk,_,hθ⟩ := unit_integer_theta_rate ht hn hr hB
  refine ⟨k/2,by positivity,?_⟩
  have hL : ∀ᶠ x : ℝ in atTop, 1≤Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop (1:ℝ),hL,
    polylog_stretched_exp_absorb (1:ℝ) C (show k/2<k by linarith)] with x hx hLx hE
  intro j hj hj'
  rw [Real.rpow_one] at hE
  refine (hθ x hx hLx j hj hj').trans ?_
  convert mul_le_mul_of_nonneg_left hE (zero_le_one.trans hx) using 1; ring

end RootTwoDot.HinzMitsuiUnitPrimePerron

end

section
namespace RootTwoDot.HinzMitsuiPrincipalPerron
open Complex Set Filter MeasureTheory
open HinzPerronRectangle HinzRieszPerronKernel
open scoped Topology



set_option maxHeartbeats 1200000 in
noncomputable def poleCut (t : ℝ) : ℂ :=
  (1-(t:ℂ))*rieszCut t/(2*(t:ℂ))

set_option maxHeartbeats 1200000 in
noncomputable def purePole (z : ℂ) : ℂ := 1/(z-1)

set_option maxHeartbeats 1200000 in
theorem poleCut_continuousAt {t : ℝ} (ht : 0<t) : ContinuousAt poleCut t := by
  have hf : ContinuousAt (fun x : ℝ=>(x:ℂ)) t := continuous_ofReal.continuousAt
  unfold poleCut
  exact ((continuousAt_const.sub hf).mul (rieszCut_continuousAt ht)).div
    (continuousAt_const.mul hf) (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr ht.ne'))

set_option maxHeartbeats 1200000 in
theorem poleCut_hasMellin {z : ℂ} (hz : 1<z.re) :
    HasMellin poleCut z (rieszKernel z*purePole z) := by
  let fNeg : ℝ→ℂ := (Ioc 0 1).indicator (fun t : ℝ=>(t:ℂ)^(-1:ℂ))
  let f₀ : ℝ→ℂ := (Ioc 0 1).indicator (fun _ : ℝ=>(1:ℂ))
  let fPos : ℝ→ℂ := (Ioc 0 1).indicator (fun t : ℝ=>(t:ℂ)^(1:ℂ))
  have hNeg := hasMellin_cpow_Ioc (-1) (s:=z) (by simpa using sub_pos.mpr hz)
  have h₀ := hasMellin_one_Ioc (zero_lt_one.trans hz)
  have hPos := hasMellin_cpow_Ioc 1 (s:=z) (by simpa using add_pos (zero_lt_one.trans hz) zero_lt_one)
  have h₀' : HasMellin (fun t=> (2:ℂ)*f₀ t) z (2*z⁻¹) := by
    simpa only [f₀,smul_eq_mul,h₀.2,one_div] using hasMellin_const_smul h₀.1 (2:ℂ)
  have hsub := hasMellin_sub hNeg.1 h₀'.1
  rw [hNeg.2,h₀'.2] at hsub
  have hsum := hasMellin_add hsub.1 hPos.1
  rw [hsub.2,hPos.2] at hsum
  have hscale := hasMellin_const_smul hsum.1 ((1/2:ℂ))
  rw [hsum.2] at hscale
  have hfun : (fun t : ℝ => (1/2:ℂ)*(fNeg t-2*f₀ t+fPos t))=poleCut := by
    funext t
    by_cases ht : t∈Ioc (0:ℝ) 1
    · have ht0 : (t:ℂ)≠0 := ofReal_ne_zero.mpr ht.1.ne'
      simp only [fNeg,f₀,fPos,poleCut,rieszCut,indicator_of_mem ht,cpow_neg_one,cpow_one,mul_one]
      field_simp
      ring
    · simp [fNeg,f₀,fPos,poleCut,rieszCut,ht]
  have h0 : z≠0 := fun h=>by rw [h,zero_re] at hz; linarith
  have h1 : z-1≠0 := sub_ne_zero.mpr (fun h=>by rw [h,one_re] at hz; linarith)
  have h2 : z+1≠0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [add_re,one_re,zero_re] at he
    linarith
  have hval : ((1/2:ℂ)*((z+(-1:ℂ))⁻¹-2*z⁻¹+(z+1)⁻¹))=rieszKernel z*purePole z := by
    rw [←sub_eq_add_neg,rieszKernel,purePole]
    field_simp [h0,h1,h2]
    ring
  have H : HasMellin (fun t : ℝ=>(1/2:ℂ)*(fNeg t-2*f₀ t+fPos t)) z
      ((1/2:ℂ)*((z+(-1:ℂ))⁻¹-2*z⁻¹+(z+1)⁻¹)) := by
    simpa only [fNeg,f₀,fPos,smul_eq_mul,one_div] using hscale
  rw [hfun,hval] at H
  exact H

set_option maxHeartbeats 1200000 in
theorem purePole_vertical_norm {c : ℝ} (hc : 1<c) (y : ℝ) :
    ‖purePole ((c:ℂ)+(y:ℂ)*I)‖≤1/(c-1) := by
  have h : c-1≤‖(c:ℂ)+(y:ℂ)*I-1‖ := by
    have h := Complex.re_le_norm ((c:ℂ)+(y:ℂ)*I-1)
    simpa [mul_re] using h
  rw [purePole,one_div,norm_inv]
  simpa only [one_div] using (inv_le_inv₀ ((sub_pos.mpr hc).trans_le h) (sub_pos.mpr hc)).mpr h

set_option maxHeartbeats 1200000 in
theorem purePole_riesz_integrable {c : ℝ} (hc : 1<c) :
    VerticalIntegrable (fun z=>rieszKernel z*purePole z) c := by
  unfold VerticalIntegrable
  have hm : Measurable (fun y : ℝ=>rieszKernel ((c:ℂ)+y*I)*purePole ((c:ℂ)+y*I)) := by
    unfold rieszKernel purePole
    fun_prop
  refine (integrable_inv_one_add_sq.const_mul (1/(c-1))).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun y=>?_ )
  rw [norm_mul]
  have h := mul_le_mul (rieszKernel_vertical_norm hc.le y) (purePole_vertical_norm hc y)
    (norm_nonneg _) (by positivity : 0≤(1+y^2)⁻¹)
  simpa only [mul_comm I, mul_comm ((1+y^2)⁻¹)] using h



set_option maxHeartbeats 1200000 in
theorem purePole_riesz_integral {c X : ℝ} (hc : 1<c) (hX : 1≤X) :
    (1/(2*Real.pi):ℝ) • (∫ y : ℝ,weighted X purePole ((c:ℂ)+(y:ℂ)*I)) =
      (((X-1)^2/(2*X):ℝ):ℂ) := by
  have hX0 : 0<X := zero_lt_one.trans_le hX
  have ht : 0<X⁻¹ := inv_pos.mpr hX0
  have h (y : ℝ) : mellin poleCut ((c:ℂ)+y*I) =
      rieszKernel ((c:ℂ)+y*I)*purePole ((c:ℂ)+y*I) :=
    (poleCut_hasMellin (by simpa [Complex.mul_re] using hc)).2
  have hi := mellinInv_mellin_eq c poleCut ht
    (poleCut_hasMellin (z:=(c:ℂ)) (by simpa using hc)).1
    (show VerticalIntegrable (mellin poleCut) c by
      unfold VerticalIntegrable; simp_rw [h]; exact purePole_riesz_integrable hc)
    (poleCut_continuousAt ht)
  unfold mellinInv at hi
  simp_rw [h,smul_eq_mul,ofReal_inv,inv_cpow_ofReal_nonneg hX0.le,cpow_neg,inv_inv] at hi
  have hp : poleCut X⁻¹=(((X-1)^2/(2*X):ℝ):ℂ) := by
    have hm : X⁻¹∈Ioc (0:ℝ) 1 := ⟨ht,inv_le_one_of_one_le₀ hX⟩
    unfold poleCut rieszCut
    rw [indicator_of_mem hm]
    push_cast
    have hN : (X:ℂ)≠0 := ofReal_ne_zero.mpr hX0.ne'
    field_simp
  rw [←hp,←hi]
  simp only [weighted]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun _=>by ring)

end RootTwoDot.HinzMitsuiPrincipalPerron

end

section
namespace RootTwoDot.HinzMitsuiPrincipalPerron
open Complex Set Filter MeasureTheory HinzRieszPerronKernel HinzRieszPerronSeries
  HinzPerronRectangle HinzPerronRightTail
open scoped Topology Interval




set_option maxHeartbeats 1200000 in
theorem smoothed_pole_bound {a : ℕ→ℂ} {G : ℂ→ℂ} {X b c T M : ℝ}
    (hX : 1≤X) (hb : (1/2:ℝ)≤b) (hc : 1<c) (hbc : b≤c)
    (hT : 0<T) (hM : 0≤M)
    (hf : DifferentiableOn ℂ (weighted X G) (box b c T))
    (hG : ∀ z∈box b c T,‖G z‖≤M)
    (hAgree : ∀ y∈Icc (-T) T,
      G ((c:ℂ)+(y:ℂ)*I)=LSeries a ((c:ℂ)+(y:ℂ)*I)-purePole ((c:ℂ)+(y:ℂ)*I))
    (ha : LSeriesSummable a (c:ℂ)) (ha0 : a 0=0) :
    ‖(∑' n : ℕ,a n*rieszCut ((n:ℝ)/X))-(((X-1)^2/(2*X):ℝ):ℂ)‖≤
      (4*M*X^b*kernelMass+8*M*X^c*(c-b)/(1+T^2)+
        2*(X^c*((∑' n : ℕ,‖LSeries.term a (c:ℂ) n‖)+1/(c-1)))/T)/(2*Real.pi) := by
  let F := fun y : ℝ=>weighted X (LSeries a) ((c:ℂ)+(y:ℂ)*I)
  let P := fun y : ℝ=>weighted X purePole ((c:ℂ)+(y:ℂ)*I)
  let V := fun y : ℝ=>F y-P y
  let A := ∑' n : ℕ,‖LSeries.term a (c:ℂ) n‖
  have hA : 0≤A := tsum_nonneg fun _=>norm_nonneg _
  have hX0 : 0<X := zero_lt_one.trans_le hX
  have hEq (y : ℝ) : F y=∑' n : ℕ,atom a c X n y := by
    let s := (c:ℂ)+(y:ℂ)*I
    change (X:ℂ)^s*rieszKernel s*(∑' n,LSeries.term a s n) =
      ∑' n,(X:ℂ)^s*rieszKernel s*LSeries.term a s n
    rw [tsum_mul_left]
  have hFmeas : AEStronglyMeasurable F := by
    rw [show F=(fun y=>∑' n : ℕ,atom a c X n y) from funext hEq]
    apply Measurable.aestronglyMeasurable
    apply Measurable.tsum
    intro n
    unfold atom LSeries.term rieszKernel
    split_ifs with he
    · simp
    · fun_prop
  have hF (y : ℝ) : ‖F y‖≤(X^c*A)*decay y := by
    rw [hEq]
    have hs : Summable (fun n=>‖LSeries.term a (c:ℂ) n‖) := summable_norm_iff.mpr ha
    have hdom (n : ℕ) : ‖atom a c X n y‖≤(X^c*decay y)*‖LSeries.term a (c:ℂ) n‖ := by
      exact (atom_norm_le hc.le hX0 a n y).trans_eq (by unfold decay; ring)
    have hsum : Summable (fun n=>‖atom a c X n y‖) :=
      Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hdom (hs.mul_left _)
    exact (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum hdom (hs.mul_left _)).trans_eq (by
      rw [tsum_mul_left]
      change X^c*decay y*A=_
      ring))
  have hPmeas : AEStronglyMeasurable P := by
    unfold P weighted rieszKernel purePole
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  have hP (y : ℝ) : ‖P y‖≤(X^c*(1/(c-1)))*decay y := by
    let s := (c:ℂ)+(y:ℂ)*I
    have hsr : s.re=c := by simp [s,mul_re]
    change ‖(X:ℂ)^s*rieszKernel s*purePole s‖ ≤ _
    rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hX0,hsr]
    have hk : ‖rieszKernel s‖≤decay y := by
      simpa [s,decay,mul_comm I] using rieszKernel_vertical_norm hc.le y
    have hA := mul_le_mul (mul_le_mul_of_nonneg_left hk (show 0≤X^c by positivity))
      (purePole_vertical_norm hc y) (norm_nonneg _) (by unfold decay; positivity)
    exact hA.trans_eq (by ring)
  have hV (y : ℝ) : ‖V y‖≤(X^c*(A+1/(c-1)))*decay y :=
    (norm_sub_le _ _).trans ((add_le_add (hF y) (hP y)).trans_eq (by ring))
  have hVm : AEStronglyMeasurable V := hFmeas.sub hPmeas
  have htr := truncation_error hT (show 0≤X^c*(A+1/(c-1)) by positivity) hVm hV
  have he : (∫ y in -T..T,V y)=vertical (weighted X G) c T := by
    unfold vertical
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by linarith : -T≤T)] at hy
    dsimp only [V,F,P,weighted]
    rw [hAgree y hy,mul_sub]
  have hBd := shift_riesz_rectangle hX hb hbc hT.le hM hf hG
  have hfull : ‖∫ y,V y‖≤4*M*X^b*kernelMass+8*M*X^c*(c-b)/(1+T^2)+
      2*(X^c*(A+1/(c-1)))/T := by
    rw [he] at htr
    rw [show (∫ y,V y)=(∫ y,V y)-vertical (weighted X G) c T+vertical (weighted X G) c T by ring]
    exact (norm_add_le _ _).trans ((add_le_add htr hBd).trans_eq (by ring))
  have hFI : Integrable F :=
    ((integrable_inv_one_add_sq.const_mul (X^c*A))).mono' hFmeas (ae_of_all _ hF)
  have hPI : Integrable P :=
    ((integrable_inv_one_add_sq.const_mul (X^c*(1/(c-1))))).mono' hPmeas (ae_of_all _ hP)
  have hmain : (1/(2*Real.pi):ℝ) • (∫ y:ℝ,V y) =
      (∑' n : ℕ,a n*rieszCut ((n:ℝ)/X))-(((X-1)^2/(2*X):ℝ):ℂ) := by
    unfold V
    rw [integral_sub hFI hPI,smul_sub,riesz_perron_series hc.le hX0 ha ha0,purePole_riesz_integral hc hX]
  rw [←hmain,norm_smul,Real.norm_of_nonneg (by positivity : 0≤1/(2*Real.pi))]
  exact (mul_le_mul_of_nonneg_left hfull (by positivity)).trans_eq (by ring)

end RootTwoDot.HinzMitsuiPrincipalPerron

end
