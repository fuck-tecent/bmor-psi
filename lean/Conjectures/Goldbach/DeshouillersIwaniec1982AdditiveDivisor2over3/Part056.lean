import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part055
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part004
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part054

section
namespace DiAdditiveResearch.Stationary
open Set Real Complex Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 550000 in
def amplitudeDirection (A : E → ℝ → ℂ) (v p : E) (y : ℝ) := fderiv ℝ (fun q => A q y) p v

set_option maxHeartbeats 550000 in
theorem amplitudeDirection_smooth {A : E → ℝ → ℂ} (hA : ContDiff ℝ ∞ (Function.uncurry A)) (v : E) :
    ContDiff ℝ ∞ (Function.uncurry (amplitudeDirection A v)) := by
  let G (u : E × ℝ) (p : E) := A p u.2
  have H : ContDiff ℝ ∞ (Function.uncurry G) := hA.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact H.fderiv_apply (g:=Prod.fst) (k:=fun _ => v) contDiff_fst contDiff_const (by simp)

set_option maxHeartbeats 550000 in
def amplitudeJets (A : E → ℝ → ℂ) (v : E) : ℕ → E → ℝ → ℂ
  | 0 => A
  | j+1 => amplitudeDirection (amplitudeJets A v j) v

set_option maxHeartbeats 550000 in
theorem amplitudeJets_smooth {A : E → ℝ → ℂ} (hA : ContDiff ℝ ∞ (Function.uncurry A)) (v : E) (j : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (amplitudeJets A v j)) := by
  induction j with
  | zero => exact hA
  | succ j ih => exact amplitudeDirection_smooth ih v

set_option maxHeartbeats 550000 in
def chartIntegral (V : ℝ) (w : ℝ → ℂ) := moment (-128) 128 V 0 w

set_option maxHeartbeats 550000 in
theorem chart_integral_deriv {A : E → ℝ → ℂ} (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (V : ℝ) {p : ℝ → E} (hp : ContDiff ℝ ∞ p) {z : ℝ} {d : E} (hd : HasDerivAt p d z) :
    HasDerivAt (fun t => chartIntegral V (A (p t))) (chartIntegral V (amplitudeDirection A d (p z))) z := by
  have hf : ContDiff ℝ ∞ (Function.uncurry (fun t y => A (p t) y)) :=
    hA.comp ((hp.comp contDiff_fst).prodMk contDiff_snd)
  have HH := moment_amplitude_derivative hf (-128) 128 V z 0
  have eq : (fun y => deriv (fun t => A (p t) y) z) = amplitudeDirection A d (p z) := by
    funext y
    have h := (hA.comp (f:=fun q : E => (q,y)) (contDiff_id.prodMk contDiff_const)).differentiable (by simp) (p z)
    exact (h.hasFDerivAt.comp_hasDerivAt z hd).deriv
  rwa [eq] at HH

set_option maxHeartbeats 550000 in
theorem chart_integral_iterated {A : E → ℝ → ℂ} (hA : ContDiff ℝ ∞ (Function.uncurry A))
    (V : ℝ) {p : ℝ → E} (hp : ContDiff ℝ ∞ p) (d : E) (hd : ∀ z,HasDerivAt p d z) (j : ℕ) :
    iteratedDeriv j (fun t => chartIntegral V (A (p t))) = fun t => chartIntegral V (amplitudeJets A d j (p t)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ,ih];funext z
    exact (chart_integral_deriv (amplitudeJets_smooth hA d j) V hp (hd z)).deriv

set_option maxHeartbeats 550000 in
theorem chart_compact_bound {A : E → ℝ → ℂ} (hA : ContDiff ℝ ∞ (Function.uncurry A)) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ V : ℝ, V ≠ 0 → ‖chartIntegral V (A p)‖ ≤ C/Real.sqrt |V| := by
  let J := Icc (-128:ℝ) 128
  have hs : IsCompact (K ×ˢ J) := hK.prod isCompact_Icc
  obtain ⟨U,hU⟩ := hs.exists_bound_of_continuousOn hA.continuous.continuousOn
  have hd := joint_y_deriv hA
  obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn hd.continuous.continuousOn
  refine ⟨(max 0 U+256*max 0 D)*8,by positivity,?_⟩
  intro p hp V hv
  have hc : ContDiff ℝ ∞ (A p) := hA.comp (f:=fun y : ℝ => (p,y)) (contDiff_const.prodMk contDiff_id)
  have H := weighted_quadratic (W:=max 0 U) (D:=max 0 D) (a:=-128) (b:=128) (by norm_num) V hv (A p) (deriv (A p))
    (fun y _ => (hc.differentiable (by simp) y).hasDerivAt)
    ((contDiff_infty_iff_deriv.mp hc).2.continuous.continuousOn)
    ((hU (p,128) ⟨hp,by norm_num [J]⟩).trans (le_max_right _ _))
    (fun y hy => (hD (p,y) ⟨hp,hy⟩).trans (le_max_right _ _))
  simpa only [chartIntegral,moment,Nat.mul_zero,pow_zero,one_mul,wave,show (128:ℝ)- -128=256 by norm_num,mul_div_assoc] using H
end
end DiAdditiveResearch.Stationary
end

section
namespace DiAdditiveResearch.Stationary
open Set Real Complex Filter DiAdditiveResearch.Signed
open scoped Topology ContDiff
noncomputable section
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Mixed frequency Hessians of any time jet of the constant-phase
integral are uniformly bounded on the entire compact parameter family. -/
theorem chart_mixed_jets {A : (P × ℝ × ℝ × ℝ) → ℝ → ℂ} (hA : ContDiff ℝ ∞ (Function.uncurry A))
    {K : Set P} (hK : IsCompact K) {J : Set ℝ} (hJ : IsCompact J) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ t ∈ J, ∀ V : ℝ, V ≠ 0 →
    MixedBound (fun a b => iteratedDeriv j (fun s => chartIntegral V (A (p,a,b,s))) t) (C/Real.sqrt |V|) := by
  let dt : P × ℝ × ℝ × ℝ := (0,0,0,1)
  let da : P × ℝ × ℝ × ℝ := (0,1,0,0)
  let db : P × ℝ × ℝ × ℝ := (0,0,1,0)
  let B := amplitudeJets A dt j
  let X := amplitudeDirection B da
  let Y := amplitudeDirection X db
  have hB := amplitudeJets_smooth hA dt j
  have hX := amplitudeDirection_smooth hB da
  have hY := amplitudeDirection_smooth hX db
  let L := K ×ˢ (Icc (0:ℝ) 2 ×ˢ (Icc (0:ℝ) 2 ×ˢ J))
  have hL : IsCompact L := hK.prod (isCompact_Icc.prod (isCompact_Icc.prod hJ))
  obtain ⟨C,hC,H⟩ := chart_compact_bound hY hL
  refine ⟨C,hC,?_⟩
  intro p hp t ht V hv
  have eq (a b : ℝ) := chart_integral_iterated hA V (p:=fun s : ℝ => (p,a,b,s))
    (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))) dt
    (fun z => (hasDerivAt_const z p).prodMk ((hasDerivAt_const z a).prodMk ((hasDerivAt_const z b).prodMk (hasDerivAt_id z)))) j
  simp_rw [eq]
  refine ⟨fun a b => chartIntegral V (X (p,a,b,t)),fun a b => chartIntegral V (Y (p,a,b,t)),?_,?_,?_⟩
  · intro a _ b _
    exact chart_integral_deriv hB V (p:=fun q : ℝ => (p,q,b,t))
      (contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)))
      ((hasDerivAt_const a p).prodMk ((hasDerivAt_id a).prodMk ((hasDerivAt_const a b).prodMk (hasDerivAt_const a t))))
  · intro a _ b _
    exact chart_integral_deriv hX V (p:=fun q : ℝ => (p,a,q,t))
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)))
      ((hasDerivAt_const b p).prodMk ((hasDerivAt_const b a).prodMk ((hasDerivAt_id b).prodMk (hasDerivAt_const b t))))
  · exact fun a ha b hb => H (p,a,b,t) ⟨hp,ha,hb,ht⟩ V hv
end
end DiAdditiveResearch.Stationary
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary DiAdditiveResearch.Signed Filter
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 650000 in
theorem profile_frequency_smooth {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (r V : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ => quadraticProfile w r (V*z)) := by
  let G (z y : ℝ) := chartWeight w r y * wave (V*z) y
  have h : ContDiff ℝ ∞ (Function.uncurry G) :=
    ((chartWeight_smooth hw r).comp contDiff_snd).mul
      (((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_fst).mul (contDiff_snd.pow 2))).mul contDiff_const).cexp)
  exact h.parametric_intervalIntegral (a:=ordinate r (1/2)) (b:=ordinate r 4)

set_option maxHeartbeats 650000 in
theorem smoothBoxWindow_frequency_smooth (W : ℝ → ℂ) (h g i : ℕ) (R x p V α β : ℝ) :
    ContDiff ℝ ∞ (smoothBoxWindow W h g i R x p V α β) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z=0
  · subst z
    apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ)<1)] with t ht
    exact smoothBoxWindow_support W h g i R x p V α β (fun H => ht.not_ge H.1)
  let a := boundedCoordinate α
  let b := boundedCoordinate β
  let r := p*Real.sqrt (b/a)
  let L := modulusShift g (2^i) h x
  let LR := Real.log (((g:ℝ)*R)^2/x)
  have hs := (contDiff_infty_iff_deriv.mp w0_contDiff).2
  have B (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : ContDiffAt ℝ ∞ (spectralModulusWindow f L a b) z := by
    have hr : ContDiffAt ℝ ∞ (modulusRatio a b) z := contDiffAt_const.div contDiffAt_id hz
    have hp : ContDiffAt ℝ ∞ (fun t : ℝ => (L,modulusRatio a b t)) z := contDiffAt_const.prodMk hr
    exact (logWindow_joint radialTest_smooth radialTest_support hf).contDiffAt.comp (f:=fun t : ℝ => (L,modulusRatio a b t)) z hp
  have P (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (fun t : ℝ => quadraticProfile (logWindow radialMeasureTest f LR) r (V*t)) :=
    profile_frequency_smooth ((logWindow_joint radialMeasureTest_smooth radialMeasureTest_support hf).comp
      (f:=fun t : ℝ => (LR,t)) (contDiff_const.prodMk contDiff_id)) r V
  change ContDiffAt ℝ ∞ (fun t : ℝ => ((coordinateGate α*coordinateGate β:ℝ):ℂ)*((R:ℂ)*
    ((deriv W x*spectralModulusWindow w0 L a b t-W x/((x+h:ℝ):ℂ)*spectralModulusWindow (deriv w0) L a b t)*
      quadraticProfile (logWindow radialMeasureTest w0 LR) r (V*t)-
    (W x/(x:ℂ)*spectralModulusWindow w0 L a b t)*quadraticProfile (logWindow radialMeasureTest (deriv w0) LR) r (V*t)))) z
  apply contDiffAt_const.mul
  apply contDiffAt_const.mul
  apply ContDiffAt.sub
  · exact (((contDiffAt_const (c:=deriv W x)).mul (B w0 w0_contDiff)).sub ((contDiffAt_const (c:=W x/((x+h:ℝ):ℂ))).mul (B (deriv w0) hs))).mul (P w0 w0_contDiff).contDiffAt
  · exact ((contDiffAt_const (c:=W x/(x:ℂ))).mul (B w0 w0_contDiff)).mul (P (deriv w0) hs).contDiffAt
end
end DiAdditiveResearch.Arithmetic
end
