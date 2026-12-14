import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part056

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary DiAdditiveResearch.Signed BlueMod.FI BlueMod.CRK
open scoped Topology ContDiff ComplexConjugate
noncomputable section

set_option maxHeartbeats 850000 in
/-- The geometric large sieve applied to the original arithmetic rectangle.
The only test-dependent inputs are mixed derivatives of the specified window. -/
theorem arithmetic_rectangle_hessian_bound {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 1 W → ∀ (h g i : ℕ) (M R x H K : ℝ),
    0 < M → x ∈ Icc (M/2) (4*M) → 0 < R → 0 < H → 0 < K → 0 < g → 0 < h/g →
    ∀ (U B : Finset ℕ) (flip : Bool), (∀ u ∈ U,0 < u) → (∀ b ∈ B,0 < b) →
    (∀ u ∈ U,(u:ℝ)/H ∈ Icc (1:ℝ) (3/2)) → (∀ b ∈ B,(b:ℝ)/K ∈ Icc (1:ℝ) (3/2)) →
    let d := h/g
    let Q := (d:ℝ)*H
    let τ := 2*Real.pi*Real.sqrt ((d:ℝ)*H*K)/(2:ℝ)^i
    let v := orientation flip*Real.sqrt (x/((g:ℝ)*d))
    let p := Real.sqrt (H*x/((g:ℝ)*K))/R
    let F := smoothBoxWindow W h g i R x p (v*τ/2)
    let Y := 8*|v*τ|
    ∀ (N : ℕ) (D E : ℝ), 2 ≤ N → 0 ≤ D → 0 ≤ E → 8*τ ≤ 1/100 →
      1 ≤ |v*τ| → Real.sqrt (2/τ) ≤ |v*τ|^(N-1) →
      (∀ l ≤ N, ∀ t ∈ Icc (1:ℝ) 8, MixedBound (fun a b => inJets F l a b t) D) →
      (∀ l ≤ 6, ∀ t ∈ Icc (0:ℝ) (Real.log 8), MixedBound (fun a b => logJets F l a b t) E) →
      ‖arithmeticRectangle W h g i M R x flip U B‖ ≤
        4*windowConstant D E*((2+Real.log (2/τ))/Y*
          Real.sqrt (C*(Y^2+Q)*((Q+1)*Y)^ε*(∑ u ∈ U,‖frequencyCoeff flip u‖^2))*
          Real.sqrt (C*(Y^2+K)*((K+1)*Y)^ε*(B.card:ℝ))) := by
  obtain ⟨C,hC,S⟩ := geometric_sieve_from_hessian hε hε'
  refine ⟨C,hC,?_⟩
  intro W hW h g i M R x H K hM hx hR hH hK hg hd U B flip hu hb hU hB
  dsimp only
  intro N D E hN hD hE hcut hz hab phys logs
  let d := h/g
  let Q := (d:ℝ)*H
  let τ := 2*Real.pi*Real.sqrt ((d:ℝ)*H*K)/(2:ℝ)^i
  let v := orientation flip*Real.sqrt (x/((g:ℝ)*d))
  let p := Real.sqrt (H*x/((g:ℝ)*K))/R
  let F := smoothBoxWindow W h g i R x p (v*τ/2)
  have hτ : 0 < τ := by dsimp only [τ,d];positivity
  have hQ : 0 < Q := mul_pos (Nat.cast_pos.mpr hd) hH
  have w₁ : ∀ n ∈ transverseIndices B,n.natAbs ≤ ⌊2*K⌋₊ := by
    intro n hn;obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp hn
    simp only [Int.natAbs_natCast];apply Nat.le_floor
    linarith [(div_le_iff₀ hK).mp (hB b hb').2]
  have w₂ : ∀ m ∈ spectralIndices d U,m.natAbs ≤ ⌊2*Q⌋₊ := by
    intro m hm;obtain ⟨u,hu',rfl⟩ := Finset.mem_image.mp hm
    simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast];apply Nat.le_floor;push_cast
    have hd' : 0 ≤ (d:ℝ) := Nat.cast_nonneg d
    have hu' := (div_le_iff₀ hH).mp (hU u hu').2
    dsimp only [Q]; nlinarith only [mul_le_mul_of_nonneg_right (show (u:ℝ) ≤ 2*H by linarith) hd']
  have eq := arithmetic_rectangle_smooth_spectral W hW h g i hM hx hR hH hK hg hd U B hu hb flip hU hB
  rw [eq]
  have estimate := S hτ v K Q D E N ⌊2*K⌋₊ ⌊2*Q⌋₊ (transverseIndices B) (spectralIndices d U)
    (fun _ => 1) (fun m => conj (frequencyCoeff flip (m.natAbs/d))) (transverseIndices_pos hb) (spectralIndices_neg hd hu) F
    (smoothBoxWindow_frequency_smooth W h g i R x p (v*τ/2)) (fun _ _ _ ht => smoothBoxWindow_support _ _ _ _ _ _ _ _ _ _ ht)
    (fun s t => (smoothBoxWindow_axes W h g i R x p (v*τ/2) s t).1) (fun s t => (smoothBoxWindow_axes W h g i R x p (v*τ/2) s t).2)
    hK hQ (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) w₁ w₂ hcut hN hz hab hD hE phys logs
  have inj {u v : ℕ} (he : -(u:ℤ)*(d:ℤ) = -(v:ℤ)*(d:ℤ)) : u=v := by
    have hd' : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    exact_mod_cast neg_injective ((mul_left_inj' hd').mp he)
  dsimp only at estimate
  unfold spectralIndices transverseIndices at estimate
  simp only [Complex.norm_conj,norm_one,one_pow,Finset.sum_const, nsmul_eq_mul,mul_one] at estimate
  rw [Finset.sum_image (fun _ _ _ _ eq => inj eq)] at estimate
  have dd : 0 < d := hd
  have ecard : (B.image (fun b : ℕ => (b:ℤ))).card = B.card := Finset.card_image_of_injective B (fun a b eq => Int.natCast_inj.mp eq)
  simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast,Nat.mul_div_cancel _ dd,ecard] at estimate
  simpa only [Q,τ,d,v,p,F,transverseIndices,spectralIndices] using estimate
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 750000 in
def positiveTime (s : ℝ) := 1+(s-1)*coordinateGate (2*s)

set_option maxHeartbeats 750000 in
theorem positiveTime_smooth : ContDiff ℝ ∞ positiveTime :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul (coordinateGate_smooth.comp (contDiff_const.mul contDiff_id)))

set_option maxHeartbeats 750000 in
theorem positiveTime_eq {s : ℝ} (hs : 1/2 ≤ s) : positiveTime s=s := by
  unfold positiveTime coordinateGate
  rw [lowWindow_zero (s:=4*(2*s)-5/2) (by linarith)];ring

set_option maxHeartbeats 750000 in
theorem positiveTime_pos (s : ℝ) : 0 < positiveTime s := by
  by_cases h : 1/2 ≤ s
  · rw [positiveTime_eq h];linarith
  by_cases h' : s ≤ 7/16
  · unfold positiveTime coordinateGate;rw [lowWindow_one (s:=4*(2*s)-5/2) (by linarith)];ring_nf;norm_num
  have hb : coordinateGate (2*s) ≤ 1 := by unfold coordinateGate;linarith [show 0 ≤ lowWindow (4*(2*s)-5/2) from w0_nonneg _]
  unfold positiveTime
  nlinarith only [mul_nonneg (show 0 ≤ 1-s by linarith) (sub_nonneg.mpr hb),show 0 < s by linarith]

set_option maxHeartbeats 750000 in
def kernelTime (intrinsic : Bool) (s : ℝ) := if intrinsic then positiveTime s else Real.exp s
set_option maxHeartbeats 750000 in
theorem kernelTime_smooth (b : Bool) : ContDiff ℝ ∞ (kernelTime b) := by cases b <;> first | exact positiveTime_smooth | exact Real.contDiff_exp
set_option maxHeartbeats 750000 in
theorem kernelTime_pos (b : Bool) (s : ℝ) : 0 < kernelTime b s := by cases b <;> first | exact positiveTime_pos s | exact Real.exp_pos s

set_option maxHeartbeats 750000 in
abbrev DivisorShape := (ℝ × ℝ × ℝ) × (ℂ × ℂ × ℂ)
set_option maxHeartbeats 750000 in
abbrev WindowPoint := DivisorShape × ℝ × ℝ × ℝ

set_option maxHeartbeats 750000 in
def chartAmplitude (intrinsic : Bool) (q : WindowPoint) (y : ℝ) : ℂ :=
  let L := q.1.1.1
  let LR := q.1.1.2.1
  let p := q.1.1.2.2
  let a := q.2.1
  let b := q.2.2.1
  let z := kernelTime intrinsic q.2.2.2
  let c := Real.sqrt z
  let α := boundedCoordinate a
  let β := boundedCoordinate b
  let r := p*Real.sqrt (β/α)
  let B (f : ℝ → ℝ) := spectralModulusWindow f L α β z
  let Q (f : ℝ → ℝ) := scaledChart (logWindow radialMeasureTest f LR) r c y
  let S := q.1.2
  ((coordinateGate a*coordinateGate b:ℝ):ℂ)*
    ((S.1*B w0-S.2.1*B (deriv w0))*Q w0 - S.2.2*B w0*Q (deriv w0)) /
      (if intrinsic then (z:ℂ) else 1)

set_option maxHeartbeats 750000 in
theorem chartAmplitude_smooth (intrinsic : Bool) :
    ContDiff ℝ ∞ (Function.uncurry (chartAmplitude intrinsic)) := by
  let E := WindowPoint × ℝ
  let a (q : E) := q.1.2.1
  let b (q : E) := q.1.2.2.1
  let L (q : E) := q.1.1.1.1
  let LR (q : E) := q.1.1.1.2.1
  let p (q : E) := q.1.1.1.2.2
  let z (q : E) := kernelTime intrinsic q.1.2.2.2
  let c (q : E) := Real.sqrt (z q)
  let α (q : E) := boundedCoordinate (a q)
  let β (q : E) := boundedCoordinate (b q)
  let r (q : E) := p q*Real.sqrt (β q/α q)
  have ha : ContDiff ℝ ∞ a := by dsimp only [a];fun_prop
  have hb : ContDiff ℝ ∞ b := by dsimp only [b];fun_prop
  have hL : ContDiff ℝ ∞ L := by dsimp only [L];fun_prop
  have hLR : ContDiff ℝ ∞ LR := by dsimp only [LR];fun_prop
  have hp : ContDiff ℝ ∞ p := by dsimp only [p];fun_prop
  have hα := boundedCoordinate_smooth.comp ha
  have hβ := boundedCoordinate_smooth.comp hb
  have hα' (q : E) : 0 < α q := by dsimp only [α];linarith [(boundedCoordinate_range (a q)).1]
  have hβ' (q : E) : 0 < β q := by dsimp only [β];linarith [(boundedCoordinate_range (b q)).1]
  have hz : ContDiff ℝ ∞ z := (kernelTime_smooth intrinsic).comp (f:=fun q : E => q.1.2.2.2) (by fun_prop)
  have hz' (q : E) : 0 < z q := kernelTime_pos .. 
  have hc : ContDiff ℝ ∞ c := hz.sqrt (fun q => (hz' q).ne')
  have hc' (q : E) : 0 < c q := Real.sqrt_pos.mpr (hz' q)
  have hr : ContDiff ℝ ∞ r := hp.mul ((hβ.div hα (fun q => (hα' q).ne')).sqrt (fun q => (div_pos (hβ' q) (hα' q)).ne'))
  have hrat : ContDiff ℝ ∞ (fun q : E => modulusRatio (α q) (β q) (z q)) :=
    (contDiff_const.mul ((hα.mul hβ).sqrt (fun q => (mul_pos (hα' q) (hβ' q)).ne'))).div hz (fun q => (hz' q).ne')
  have B (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun q : E => spectralModulusWindow f (L q) (α q) (β q) (z q)) :=
    (logWindow_joint radialTest_smooth radialTest_support hf).comp (f:=fun q : E => (L q,modulusRatio (α q) (β q) (z q))) (hL.prodMk hrat)
  have Q (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun q : E => scaledChart (logWindow radialMeasureTest f (LR q)) (r q) (c q) q.2) :=
    (Complex.ofRealCLM.contDiff.comp (hc.inv (fun q => (hc' q).ne'))).mul
      ((logChart_joint radialMeasureTest_smooth radialMeasureTest_support hf).comp
        (f:=fun q : E => ((LR q,r q),q.2/c q)) ((hLR.prodMk hr).prodMk (contDiff_snd.div hc (fun q => (hc' q).ne'))))
  have h₁ : ContDiff ℝ ∞ (fun q : E => q.1.1.2.1) := by fun_prop
  have h₂ : ContDiff ℝ ∞ (fun q : E => q.1.1.2.2.1) := by fun_prop
  have h₃ : ContDiff ℝ ∞ (fun q : E => q.1.1.2.2.2) := by fun_prop
  have hs := (contDiff_infty_iff_deriv.mp w0_contDiff).2
  have hd : ContDiff ℝ ∞ (fun q : E => if intrinsic then (z q:ℂ) else 1) := by cases intrinsic <;> first | exact contDiff_const | exact Complex.ofRealCLM.contDiff.comp hz
  have hd' (q : E) : (if intrinsic then (z q:ℂ) else 1) ≠ 0 := by split_ifs <;> first | exact Complex.ofReal_ne_zero.mpr (hz' q).ne' | exact one_ne_zero
  have num := (Complex.ofRealCLM.contDiff.comp ((coordinateGate_smooth.comp ha).mul (coordinateGate_smooth.comp hb))).mul
    ((((h₁.mul (B w0 w0_contDiff)).sub (h₂.mul (B _ hs))).mul (Q w0 w0_contDiff)).sub ((h₃.mul (B w0 w0_contDiff)).mul (Q _ hs)))
  have invz : ContDiff ℝ ∞ (fun q : E => if intrinsic then (z q)⁻¹ else 1) := by
    by_cases hb : intrinsic = true <;> simp only [hb,ite_true,ite_false] <;> first | exact contDiff_const | exact hz.inv (fun q => (hz' q).ne')
  convert num.mul (Complex.ofRealCLM.contDiff.comp invz) using 1
  funext q
  dsimp only [Function.uncurry,Function.comp_apply,chartAmplitude,Complex.ofRealCLM_apply,a,b,α,β,L,LR,z,c,p,r]
  split_ifs <;> simp [div_eq_mul_inv]
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary Filter
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 650000 in
theorem chart_linear (V : ℝ) (a b c d : ℂ) (u w : ℝ → ℂ) (hu : Continuous u) (hw : Continuous w) :
    chartIntegral V (fun y => a*(b*u y-c*w y)/d) =
      a*(b*chartIntegral V u-c*chartIntegral V w)/d := by
  have hφ : Continuous (wave V) := continuous_iff_continuousAt.mpr (fun t => (wave_hasDerivAt V t).continuousAt)
  unfold chartIntegral moment;simp only [Nat.mul_zero,pow_zero,one_mul]
  have eq : (fun y => a*(b*u y-c*w y)/d*wave V y) =
      fun y => (a/d)*(b*(u y*wave V y)-c*(w y*wave V y)) := by funext y; ring
  rw [eq,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (f:=fun y => b*(u y*wave V y)) (g:=fun y => c*(w y*wave V y))
    (((hu.mul hφ).intervalIntegrable (-128) 128).const_mul b) (((hw.mul hφ).intervalIntegrable (-128) 128).const_mul c),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul];ring

set_option maxHeartbeats 650000 in
theorem divisor_log_clip {χ : ℝ → ℂ} (hχ : ∀ t ∉ Ioo (1/2:ℝ) 4,χ t=0)
    (L : ℝ) (f : ℝ → ℝ) (hf : f ∈ ({w0,deriv w0}:Set (ℝ→ℝ))) :
    logWindow χ f L = logWindow χ f (clipShift L) := by
  rcases hf with hf|hf
  · subst f;exact logWindow_clip hχ (fun x hx => w0_eq_one_of_le hx) (fun x hx => w0_eq_zero_of_ge hx) L
  · change f=deriv w0 at hf;subst f
    exact logWindow_clip hχ (fun x hx => deriv_w0_off (by rw [abs_of_nonpos (by linarith)];linarith))
      (fun x hx => deriv_w0_off (by rw [abs_of_nonneg (by linarith)];linarith)) L

set_option maxHeartbeats 650000 in
def actualShape (W : ℝ → ℂ) (h g i : ℕ) (R x p B : ℝ) : DivisorShape :=
  ((clipShift (modulusShift g (2^i) h x),clipShift (Real.log (((g:ℝ)*R)^2/x)),p),
   (deriv W x/(B:ℂ),(W x/((x+h:ℝ):ℂ))/(B:ℂ),(W x/(x:ℂ))/(B:ℂ)))

set_option maxHeartbeats 650000 in
theorem chart_represents_window (W : ℝ → ℂ) (h g i : ℕ) (R x p V B : ℝ)
    (intrinsic : Bool) (a b t : ℝ) (hr : p*Real.sqrt (boundedCoordinate b/boundedCoordinate a) ∈ Icc (1/64:ℝ) 64)
    (ht : kernelTime intrinsic t ≤ 16)
    (h₁ : (B:ℂ)*(deriv W x/(B:ℂ)) = deriv W x)
    (h₂ : (B:ℂ)*((W x/((x+h:ℝ):ℂ))/(B:ℂ)) = W x/((x+h:ℝ):ℂ))
    (h₃ : (B:ℂ)*((W x/(x:ℂ))/(B:ℂ)) = W x/(x:ℂ)) :
    let z := kernelTime intrinsic t
    smoothBoxWindow W h g i R x p V a b z / (if intrinsic then (z:ℂ) else 1) =
      ((R:ℂ)*B)*chartIntegral V (chartAmplitude intrinsic (actualShape W h g i R x p B,a,b,t)) := by
  let z := kernelTime intrinsic t
  let c := Real.sqrt z
  let r := p*Real.sqrt (boundedCoordinate b/boundedCoordinate a)
  let L := modulusShift g (2^i) h x
  let LR := Real.log (((g:ℝ)*R)^2/x)
  let d : ℂ := if intrinsic then (z:ℂ) else 1
  let S := (actualShape W h g i R x p B).2
  let A (f : ℝ → ℝ) := spectralModulusWindow f (clipShift L) (boundedCoordinate a) (boundedCoordinate b) z
  let Q (f : ℝ → ℝ) := scaledChart (logWindow radialMeasureTest f (clipShift LR)) r c
  let G : ℂ := ((coordinateGate a*coordinateGate b:ℝ):ℂ)
  have hz := kernelTime_pos intrinsic t
  have hc : 0 < c := Real.sqrt_pos.mpr hz
  have hc' : c ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num,by dsimp only [z] at *;linarith⟩
  have smooth (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : Continuous (logWindow radialMeasureTest f (clipShift LR)) :=
    (logWindow_joint radialMeasureTest_smooth radialMeasureTest_support hf).continuous.comp
      (f:=fun y : ℝ => (clipShift LR,y)) (continuous_const.prodMk continuous_id)
  have cq (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : Continuous (Q f) := by
    have hw := smooth f hf
    have hchart : Continuous (chartWeight (logWindow radialMeasureTest f (clipShift LR)) r) :=
      (continuous_const.div rad_smooth.continuous (fun y => (rad_pos y).ne')).smul (hw.comp (radius_smooth r).continuous)
    exact continuous_const.mul (hchart.comp (f:=fun y : ℝ => y/c) (continuous_id.div_const _))
  have prof (f : ℝ → ℝ) (hmem : f ∈ ({w0,deriv w0}:Set (ℝ→ℝ))) (hf : ContDiff ℝ ∞ f) :
      quadraticProfile (logWindow radialMeasureTest f LR) r (V*z) = chartIntegral V (Q f) := by
    rw [divisor_log_clip radialMeasureTest_support LR f hmem]
    have H := profile_constant_phase (smooth f hf)
      (fun y hy => by simp [logWindow,radialMeasureTest_support y hy]) hr hc hc' V
    rw [show c^2=z from Real.sq_sqrt hz.le] at H
    exact H
  have M (f : ℝ → ℝ) (hf : f ∈ ({w0,deriv w0}:Set (ℝ→ℝ))) :
      spectralModulusWindow f L (boundedCoordinate a) (boundedCoordinate b) z = A f :=
    congrFun (divisor_log_clip radialTest_support L f hf) (modulusRatio (boundedCoordinate a) (boundedCoordinate b) z)
  have df := (contDiff_infty_iff_deriv.mp w0_contDiff).2
  have mem₀ : w0 ∈ ({w0,deriv w0}:Set (ℝ→ℝ)) := by simp
  have mem₁ : deriv w0 ∈ ({w0,deriv w0}:Set (ℝ→ℝ)) := by simp
  have eq := chart_linear V G (S.1*A w0-S.2.1*A (deriv w0)) (S.2.2*A w0) d (Q w0) (Q (deriv w0)) (cq w0 w0_contDiff) (cq _ df)
  change G*((R:ℂ)*((deriv W x*spectralModulusWindow w0 L _ _ z-W x/((x+h:ℝ):ℂ)*spectralModulusWindow (deriv w0) L _ _ z)*
    quadraticProfile (logWindow radialMeasureTest w0 LR) r (V*z) -
    W x/(x:ℂ)*spectralModulusWindow w0 L _ _ z*quadraticProfile (logWindow radialMeasureTest (deriv w0) LR) r (V*z)))/d = (R:ℂ)*B*_
  rw [show chartIntegral V (chartAmplitude intrinsic (actualShape W h g i R x p B,a,b,t)) = _ from eq,
    prof _ mem₀ w0_contDiff,prof _ mem₁ df,M _ mem₀,M _ mem₁]
  change _ = (R:ℂ)*((B:ℝ):ℂ)*(G*((S.1*A w0-S.2.1*A (deriv w0))*chartIntegral V (Q w0)-S.2.2*A w0*chartIntegral V (Q (deriv w0)))/d)
  change (B:ℂ)*S.1 = _ at h₁
  change (B:ℂ)*S.2.1 = _ at h₂
  change (B:ℂ)*S.2.2 = _ at h₃
  linear_combination (norm := ring) -(G*(R:ℂ)*A w0*chartIntegral V (Q w0)/d)*h₁ +
    (G*(R:ℂ)*A (deriv w0)*chartIntegral V (Q w0)/d)*h₂ +
    (G*(R:ℂ)*A w0*chartIntegral V (Q (deriv w0))/d)*h₃
end
end DiAdditiveResearch.Arithmetic
end
