import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part050

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary DiAdditiveResearch.Signed
open Erdos287.KuznetsovRadial Erdos287.MaassPoincare BlueMod.CRK
open scoped Topology ContDiff ComplexConjugate
noncomputable section

set_option maxHeartbeats 650000 in
private theorem integral_at_spectral_argument {x R σ : ℝ} (hx : 0 < x) (hR : 0 < R) (hσ : σ ≠ 0)
    (g d h k : ℕ) (hg : 0 < g) (hd : 0 < d) (hh : 0 < h) (hk : 0 < k)
    (q : Modulus 1) (w : ℝ → ℂ) (hw : Continuous w) :
    let a := (q.val:ℝ)
    let t := ordinaryPhysicalArgument (k:ℤ) (-(h:ℤ)*(d:ℤ)) q
    let v := σ*Real.sqrt (x/((g:ℝ)*d))
    let r₀ := Real.sqrt ((h:ℝ)*x/((g:ℝ)*k))/R
    (∫ r in R/2..4*R, w r * eC ((σ*(h:ℝ)*x/((g:ℝ)*a))/r + (σ*k/a)*r)) =
      Complex.exp (Complex.I*(v:ℂ)*(t:ℂ)) *
      ((R:ℂ)*quadraticProfile (fun s => (s:ℂ)*w (R*s)) r₀ (v*t/2)) := by
  have ha : (0:ℝ) < q.val := Nat.cast_pos.mpr (Nat.pos_of_neZero q.val)
  have hcoords := physical_coordinates (Nat.cast_pos.mpr hh) (Nat.cast_pos.mpr hk) hx
    (Nat.cast_pos.mpr hg) ha hR hσ
  dsimp only at hcoords
  obtain ⟨hpos,hr,hv⟩ := hcoords
  have harg := fixed_shift_physical_phase hx.le hg hd q (-(h:ℤ)) (k:ℤ)
  simp only [Int.natAbs_neg,Int.natAbs_natCast] at harg
  let t := ordinaryPhysicalArgument (k:ℤ) (-(h:ℤ)*(d:ℤ)) q
  let v := σ*Real.sqrt (x/((g:ℝ)*d))
  let r₀ := Real.sqrt ((h:ℝ)*x/((g:ℝ)*k))/R
  have he : 2*(2*Real.pi*(σ*(k:ℝ)/q.val)*R*r₀) = v*t := by
    rw [hr] at hv
    calc _ = _ := hv
         _ = _ := by simpa only [v,t,mul_assoc] using congrArg (fun z : ℝ => σ*z) harg.symm
  have hp : 2*Real.pi*(σ*(k:ℝ)/q.val)*R*r₀ = v*t/2 := by linarith
  have hi := completed_stationary_integral hR (σ*(h:ℝ)*x/((g:ℝ)*q.val)) (σ*k/(q.val:ℝ)) hpos w hw
  dsimp only at hi
  rw [hr] at hi
  change _ = (R:ℂ)*Complex.exp (((2*(2*Real.pi*(σ*(k:ℝ)/q.val)*R*r₀):ℝ):ℂ)*I)*
    quadraticProfile (fun s => (s:ℂ)*w (R*s)) r₀ (2*Real.pi*(σ*(k:ℝ)/q.val)*R*r₀) at hi
  rw [he,hp] at hi
  refine hi.trans ?_
  rw [Complex.ofReal_mul,show (v:ℂ)*(t:ℂ)*I = I*(v:ℂ)*(t:ℂ) by ring]
  ring


set_option maxHeartbeats 650000 in
/-- The radial test for Lebesgue measure in the actual Poisson integral. -/
def radialMeasureTest (s : ℝ) : ℂ := (s:ℂ)*radialTest s

set_option maxHeartbeats 650000 in
theorem radialMeasureTest_smooth : ContDiff ℝ ∞ radialMeasureTest :=
  Complex.ofRealCLM.contDiff.mul radialTest_smooth

set_option maxHeartbeats 650000 in
theorem radialMeasureTest_support (s : ℝ) (hs : s ∉ Ioo (1/2:ℝ) 4) : radialMeasureTest s=0 := by
  simp [radialMeasureTest,radialTest_support s hs]

set_option maxHeartbeats 650000 in
/-- The arithmetic mode itself is exactly a modulated combination of the
two smooth profiles with the Jacobian retained, in either stationary orientation. -/
theorem actual_mode_spectral_identity (W : ℝ → ℂ) (h g u b : ℕ) (q : Modulus 1)
    {R x σ : ℝ} (hR : 0 < R) (hx : 0 < x) (hσ : σ ≠ 0) (hg : 0 < g) (hd : 0 < h/g)
    (hu : 0 < u) (hb : 0 < b) (k l : ℤ) (hk : -(k:ℝ)=σ*u) (hl : (l:ℝ)=σ*b) :
    let a := q.val
    let t := ordinaryPhysicalArgument (b:ℤ) (-(u:ℤ)*((h/g:ℕ):ℤ)) q
    let v := σ*Real.sqrt (x/((g:ℝ)*(h/g:ℕ)))
    let r₀ := Real.sqrt ((u:ℝ)*x/((g:ℝ)*b))/R
    let L := Real.log (((g:ℝ)*R)^2/x)
    let P (f : ℝ → ℝ) := quadraticProfile (logWindow radialMeasureTest f L) r₀ (v*t/2)
    dualMode W h g a k l R x =
      ((a:ℂ)⁻¹*conj (signedKl a (k*((h/g:ℕ):ℤ)) l)) *
      (Complex.exp (I*(v:ℂ)*(t:ℂ))*(R:ℂ)*
      (deriv (longitudinal W h g a) x * P w0 -
        (longitudinal W h g a x/(x:ℂ))*P (deriv w0))) := by
  let a := q.val
  let L := Real.log (((g:ℝ)*R)^2/x)
  let t := ordinaryPhysicalArgument (b:ℤ) (-(u:ℤ)*((h/g:ℕ):ℤ)) q
  let v := σ*Real.sqrt (x/((g:ℝ)*(h/g:ℕ)))
  let r₀ := Real.sqrt ((u:ℝ)*x/((g:ℝ)*b))/R
  let e (r:ℝ) := eC (((σ*(u:ℝ)*x)/((g:ℝ)*a))/r+(σ*b/(a:ℝ))*r)
  let G (f : ℝ → ℝ) (r : ℝ) := logWindow radialTest f L (r/R)
  let P (f : ℝ → ℝ) := quadraticProfile (logWindow radialMeasureTest f L) r₀ (v*t/2)
  have cont (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : Continuous (G f) :=
    (logWindow_joint radialTest_smooth radialTest_support hf).continuous.comp (f:=fun r : ℝ => (L,r/R))
      (continuous_const.prodMk (continuous_id.div_const R))
  have intg (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
      IntervalIntegrable (fun r => G f r*e r) volume (R/2) (4*R) := by
    apply ContinuousOn.intervalIntegrable
    apply (cont f hf).continuousOn.mul
    dsimp only [e,eC]
    apply ContinuousOn.cexp
    fun_prop (disch := (intro r hr;rw [uIcc_of_le (by linarith)] at hr;dsimp;linarith [hr.1]))
  have comp (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
      (∫ r in R/2..4*R,G f r*e r) = Complex.exp (I*(v:ℂ)*(t:ℂ))*((R:ℂ)*P f) := by
    have H := integral_at_spectral_argument hx hR hσ g (h/g) u b hg hd hu hb q (G f) (cont f hf)
    have eq : (fun s : ℝ => (s:ℂ)*G f (R*s)) = logWindow radialMeasureTest f L := by
      funext s;dsimp only [G,logWindow,radialMeasureTest];rw [mul_div_cancel_left₀ s hR.ne'];ring
    dsimp only at H;rw [eq] at H;exact H
  let X := deriv (longitudinal W h g a) x
  let Y := longitudinal W h g a x/(x:ℂ)
  have hfun : (fun r => radialBoundary W h g a R x r * eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(l:ℝ)*r/(a:ℝ))) =
      fun r => X*(G w0 r*e r) - Y*(G (deriv w0) r*e r) := by
    funext r;dsimp only [radialBoundary,G,X,Y,L,e];rw [hk,hl,show ∀ r : ℝ, σ*(b:ℝ)*r/(a:ℝ) = σ*b/(a:ℝ)*r by intro;ring];ring
  have df := (contDiff_infty_iff_deriv.mp w0_contDiff).2
  dsimp only [dualMode]
  apply congrArg ((fun z : ℂ => ((a:ℂ)⁻¹*conj (signedKl a (k*((h/g:ℕ):ℤ)) l))*z))
  rw [hfun,intervalIntegral.integral_sub ((intg w0 w0_contDiff).const_mul X) ((intg _ df).const_mul Y),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,comp w0 w0_contDiff,comp _ df]
  dsimp only [X,Y,P,v,t,a,L,r₀];ring
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Real Complex Set MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary
open Erdos287.KuznetsovRadial Erdos287.MaassPoincare
noncomputable section

def modulusRatio (α β z : ℝ) := 2*Real.sqrt (α*β)/z

def spectralModulusWindow (f : ℝ → ℝ) (L α β z : ℝ) := logWindow radialTest f L (modulusRatio α β z)

theorem modulus_ratio_at_argument {A H K : ℝ} (hA : 0 < A) (hH : 0 < H) (hK : 0 < K)
    (u b d : ℕ) (hu : 0 < u) (hb : 0 < b) (hd : 0 < d) (q : Modulus 1) :
    let τ := 2*Real.pi*Real.sqrt ((d:ℝ)*H*K)/A
    let t := ordinaryPhysicalArgument (b:ℤ) (-(u:ℤ)*(d:ℤ)) q
    modulusRatio ((b:ℝ)/K) ((u:ℝ)/H) (t/τ) = (q.val:ℝ)/A := by
  dsimp only [ordinaryPhysicalArgument,modulusRatio]
  simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast,Nat.cast_mul]
  have hr : Real.sqrt ((b:ℝ)/K*((u:ℝ)/H))*Real.sqrt ((d:ℝ)*H*K) = Real.sqrt ((b:ℝ)*(u*d)) := by
    rw [←Real.sqrt_mul (by positivity)];congr 1;field_simp <;> ring
  have hq : 0 < (q.val:ℝ) := Nat.cast_pos.mpr q.property.1
  rw [show (b:ℝ)/K*((u:ℝ)/H) = (b:ℝ)*u/(K*H) by ring,
    show (d:ℝ)*H*K = K*H*d by ring,show (b:ℝ)*(u*d) = (b:ℝ)*u*d by ring] at hr
  field_simp [hA.ne',Real.pi_ne_zero,(Real.sqrt_pos.mpr (by positivity : (0:ℝ)<b*(u*(d:ℝ)))).ne',
    (Real.sqrt_pos.mpr (by positivity : (0:ℝ)<d*H*K)).ne',hq.ne'] <;> nlinarith only [hr]

theorem spectral_modulus_support (f : ℝ → ℝ) (L : ℝ) {α β : ℝ} (ha : α ∈ Icc (1:ℝ) 2)
    (hb : β ∈ Icc (1:ℝ) 2) {z : ℝ} (hz : z ∉ Icc (1:ℝ) 8) : spectralModulusWindow f L α β z = 0 := by
  have hlow : 1 ≤ Real.sqrt (α*β) := Real.le_sqrt_of_sq_le (by nlinarith only [one_le_mul_of_one_le_of_one_le ha.1 hb.1])
  have hup : Real.sqrt (α*β) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith only [mul_le_mul ha.2 hb.2 (by linarith [hb.1]) (by norm_num : (0:ℝ) ≤ 2)]⟩
  have hout : modulusRatio α β z ∉ Ioo (1/2:ℝ) (3/2) := by
    intro hin
    by_cases hz0 : 0 < z
    · have h₁ := (lt_div_iff₀ hz0).mp hin.1
      have h₂ := (div_lt_iff₀ hz0).mp hin.2
      exact hz ⟨by linarith,by linarith⟩
    · have hn : modulusRatio α β z ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hz0)
      linarith [hin.1]
  simp [spectralModulusWindow,logWindow,radialTest,radialWindow_support _ hout]

theorem longitudinal_beyond_modulus {M x : ℝ} (hm : 0 < M) (hx : x ∈ Icc (M/2) (4*M))
    (W : ℝ → ℂ) (hW : ContDiff ℝ 1 W) (h g a : ℕ) (hg : 0 < g) (ha : weilDivisorLimit M h g < a) :
    longitudinal W h g a x=0 ∧ deriv (longitudinal W h g a) x=0 := by
  have hx0 : 0 < x := by linarith [hx.1]
  have ha0 : 0 < a := lt_of_le_of_lt (Nat.zero_le _) ha
  have hg' : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
  have hl : 2*Real.sqrt (4*M+h)/(g:ℝ) < a := (Nat.floor_lt' ha0.ne').mp ha
  have hsq := mul_self_lt_mul_self (show 0 ≤ 2*Real.sqrt (4*M+h) by positivity) ((div_lt_iff₀ hg').mp hl)
  have hY : 0 ≤ 4*M+h := by positivity
  have hy : 0 < x+(h:ℝ) := by positivity
  have harg : 2 ≤ ((g:ℝ)*a)^2/(x+h) := (le_div_iff₀ hy).mpr (by nlinarith [Real.sq_sqrt hY,hx.2,Nat.cast_nonneg (α:=ℝ) h])
  have ht : 1/2 ≤ Real.log (((g:ℝ)*a)^2/(x+h)) := by linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) harg,Real.log_two_gt_d9]
  have hd := deriv_w0_off (le_trans ht (le_abs_self _))
  rw [longitudinal_deriv_formula W hW h g a hg ha0 hx0]
  simp [longitudinal,w0_eq_zero_of_ge ht,hd]
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary DiAdditiveResearch.Signed
open Erdos287.KuznetsovRadial Erdos287.MaassPoincare
open scoped Topology ContDiff ComplexConjugate
noncomputable section

set_option maxHeartbeats 650000 in
/-- Smooth part of the normalized spectral test that gives the physical
Poisson modulus weight. The oscillating exponential is kept by rawPhysicalSum. -/
def divisorSpectralWindow (W : ℝ → ℂ) (h g i : ℕ) (R x r₀ V α β z : ℝ) : ℂ :=
  let L := modulusShift g (2^i) h x
  let B (f : ℝ → ℝ) := spectralModulusWindow f L α β z
  let LR := Real.log (((g:ℝ)*R)^2/x)
  let P (f : ℝ → ℝ) := quadraticProfile (logWindow radialMeasureTest f LR) r₀ (V*z)
  (R:ℂ)*((deriv W x*B w0 - W x/((x+h:ℝ):ℂ)*B (deriv w0))*P w0 -
    (W x/(x:ℂ)*B w0)*P (deriv w0))

set_option maxHeartbeats 650000 in
theorem divisorSpectralWindow_support (W : ℝ → ℂ) (h g i : ℕ) (R x r₀ V : ℝ)
    {α β z : ℝ} (ha : α ∈ Icc (1:ℝ) 2) (hb : β ∈ Icc (1:ℝ) 2) (hz : z ∉ Icc (1:ℝ) 8) :
    divisorSpectralWindow W h g i R x r₀ V α β z = 0 := by
  simp [divisorSpectralWindow,spectral_modulus_support _ _ ha hb hz]

set_option maxHeartbeats 650000 in
theorem actual_weight_at_argument (W : ℝ → ℂ) (hW : ContDiff ℝ 1 W)
    (h g i u b : ℕ) (q : Modulus 1) {R x σ H K : ℝ} (hR : 0 < R) (hx : 0 < x) (hσ : σ ≠ 0)
    (hH : 0 < H) (hK : 0 < K) (hg : 0 < g) (hd : 0 < h/g) (hu : 0 < u) (hb : 0 < b)
    (k l : ℤ) (hk : -(k:ℝ)=σ*u) (hl : (l:ℝ)=σ*b) :
    let τ := 2*Real.pi*Real.sqrt (((h/g:ℕ):ℝ)*H*K)/(2:ℝ)^i
    let t := ordinaryPhysicalArgument (b:ℤ) (-(u:ℤ)*((h/g:ℕ):ℤ)) q
    let v := σ*Real.sqrt (x/((g:ℝ)*(h/g:ℕ)))
    let r₀ := Real.sqrt ((u:ℝ)*x/((g:ℝ)*b))/R
    (radialWeight i q.val:ℂ)*modeAt W h g q.val k l R x =
      conj (signedKl q.val (k*((h/g:ℕ):ℤ)) l)*((1/(q.val:ℝ):ℝ) •
      (Complex.exp (I*(v:ℂ)*(t:ℂ))*divisorSpectralWindow W h g i R x r₀ (v*τ/2) ((b:ℝ)/K) ((u:ℝ)/H) (t/τ))) := by
  let τ := 2*Real.pi*Real.sqrt (((h/g:ℕ):ℝ)*H*K)/(2:ℝ)^i
  let t := ordinaryPhysicalArgument (b:ℤ) (-(u:ℤ)*((h/g:ℕ):ℤ)) q
  let v := σ*Real.sqrt (x/((g:ℝ)*(h/g:ℕ)))
  have hτ : 0 < τ := by dsimp [τ];positivity
  have ev := modulus_ratio_at_argument (A:=(2:ℝ)^i) (by positivity) hH hK u b (h/g) hu hb hd q
  have ep : (v*τ/2)*(t/τ) = v*t/2 := by field_simp [hτ.ne'] <;> ring
  have shift := modulus_shift_identity g q.val (2^i) h hx hg q.property.1 (by positivity)
  push_cast at shift
  have eq (f : ℝ → ℝ) : spectralModulusWindow f (modulusShift g (2^i) h x) ((b:ℝ)/K) ((u:ℝ)/H) (t/τ) =
      (radialWeight i q.val:ℂ)*(f (Real.log (((g:ℝ)*q.val)^2/(x+h))):ℝ) := by
    dsimp only [spectralModulusWindow,logWindow];rw [ev,shift];rfl
  have act := actual_mode_spectral_identity W h g u b q hR hx hσ hg hd hu hb k l hk hl
  dsimp only at act ⊢
  rw [modeAt,dif_neg q.property.1.ne',act,longitudinal_deriv_formula W hW h g q.val hg q.property.1 hx]
  dsimp only [divisorSpectralWindow,longitudinal]
  rw [eq w0,eq (deriv w0),ep,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one]
  dsimp only [v,t]
  simp only [Complex.ofReal_natCast]
  ring
end
end DiAdditiveResearch.Arithmetic
end
