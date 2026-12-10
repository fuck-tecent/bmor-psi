import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtOneSidedOscillatoryInteriorAssembly.GrhAnchoredLogDeriv
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEnvelope
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinReflectedTail
import Conjectures.Goldbach.AlpogeRouteWeightedConductorBudget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinShortenedExterior.Assembly
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFinitePrimitiveConductorActualBudget.Assembly


/- Cubic extension of the public two-strip integration argument in the project's
AlpogeRouteRatiosExplicitLogDerivativeTail.PolyTail by dts0 (58663e27, Apache-2.0).
The mixing measurability, contour continuity and two-strip majorant arguments
also adapt that contribution's MellinEnvelope and parent module. -/

open Set Filter MeasureTheory
open scoped Topology

namespace OneSidedOscTailMoment
noncomputable section

def poly (L : ℝ × ℝ) (x : ℝ) := (1+x)*(1+4*x)*(L.1+L.2*x)

def tailA (k : ℝ) (L : ℝ × ℝ) (x : ℝ) :=
  L.1/k+(5*L.1+L.2)*(x/k+1/k^2)+(4*L.1+5*L.2)*(x^2/k+2*x/k^2+2/k^3)+
  4*L.2*(x^3/k+3*x^2/k^2+6*x/k^3+6/k^4)

def profile (k : ℝ) (L : ℝ × ℝ) (x : ℝ) := poly L |x| * Real.exp (-k*|x|)
private def raw (k : ℝ) (L : ℝ × ℝ) (x : ℝ) := poly L x * Real.exp (-k*x)
private def anti (k : ℝ) (L : ℝ × ℝ) (x : ℝ) := -(Real.exp (-k*x)*tailA k L x)

private def c0 (k : ℝ) (L : ℝ × ℝ) := tailA k L 0
private def c1 (k : ℝ) (L : ℝ × ℝ) := (5*L.1+L.2)/k+2*(4*L.1+5*L.2)/k^2+24*L.2/k^3
private def c2 (k : ℝ) (L : ℝ × ℝ) := (4*L.1+5*L.2)/k+12*L.2/k^2
private def c3 (k : ℝ) (L : ℝ × ℝ) := 4*L.2/k

private theorem expand (k : ℝ) (L : ℝ × ℝ) (x : ℝ) :
    tailA k L x = c0 k L+c1 k L*x+c2 k L*x^2+c3 k L*x^3 := by
  unfold c0 c1 c2 c3 tailA
  ring

private theorem deriv_anti {k : ℝ} (hk : 0<k) (L : ℝ × ℝ) (x : ℝ) :
    HasDerivAt (anti k L) (raw k L x) x := by
  have he := ((hasDerivAt_id x).const_mul (-k)).exp
  have ha := ((((hasDerivAt_id x).const_mul (c1 k L)).const_add (c0 k L)).add
    (((hasDerivAt_id x).pow 2).const_mul (c2 k L))).add (((hasDerivAt_id x).pow 3).const_mul (c3 k L))
  convert (he.mul ha).neg using 1
  · funext y
    simp [anti,expand]
  · dsimp [raw,poly,c0,c1,c2,c3,tailA]
    field_simp [hk.ne']
    ring

private theorem anti_tendsto {k : ℝ} (hk : 0<k) (L : ℝ × ℝ) :
    Tendsto (anti k L) atTop (𝓝 0) := by
  have he : Tendsto (fun x:ℝ => Real.exp (-k*x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 k hk
  have hx : Tendsto (fun x:ℝ => x*Real.exp (-k*x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 k hk
  have hpow (n : ℕ) : Tendsto (fun x:ℝ => x^n*Real.exp (-k*x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) k hk
  have hh := ((((he.const_mul (c0 k L)).add (hx.const_mul (c1 k L))).add
    ((hpow 2).const_mul (c2 k L))).add ((hpow 3).const_mul (c3 k L))).neg
  convert hh using 1
  · funext x
    simp [anti,expand]
    ring
  · simp

private theorem raw_nonneg (k : ℝ) {L : ℝ × ℝ} {x : ℝ}
    (hL : 0≤L.1 ∧ 0≤L.2) (hx : 0≤x) : 0≤raw k L x := by
  obtain ⟨ha,hb⟩ := hL
  unfold raw poly
  positivity

private theorem one_side {k T : ℝ} {L : ℝ × ℝ} (hk : 0<k) (hL : 0≤L.1 ∧ 0≤L.2) (hT : 0≤T) :
    IntegrableOn (raw k L) (Ioi T) ∧ (∫ x in Ioi T,raw k L x)=Real.exp (-k*T)*tailA k L T := by
  have h := integrableOn_Ioi_deriv_of_nonneg' (a:=T) (fun x _=>deriv_anti hk L x)
    (fun x hx=>raw_nonneg k hL (hT.trans (mem_Ioi.mp hx).le)) (anti_tendsto hk L)
  refine ⟨h,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _=>deriv_anti hk L x) h (anti_tendsto hk L)]
  simp [anti]

theorem profile_integrable {k : ℝ} {L : ℝ × ℝ} (hk : 0<k) (hL : 0≤L.1 ∧ 0≤L.2) : Integrable (profile k L) := by
  have hf : IntegrableOn (profile k L) (Ioi 0) :=
    (one_side hk hL le_rfl).1.congr_fun
      (fun x hx=>by simp [raw,profile,abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  have hleft : IntegrableOn (profile k L) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    have m : MeasurableEmbedding (fun x:ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def,profile,abs_neg,neg_preimage,neg_Iic,neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf
  simpa only [IntegrableOn,Iic_union_Ioi,Measure.restrict_univ] using hleft.union hf

theorem profile_nonneg {L : ℝ × ℝ} (hL : 0≤L.1 ∧ 0≤L.2) (k x : ℝ) : 0≤profile k L x :=
  raw_nonneg k hL (abs_nonneg x)

theorem profile_full {k : ℝ} {L : ℝ × ℝ} (hk : 0<k) (hL : 0≤L.1 ∧ 0≤L.2) : (∫ x,profile k L x)=2*tailA k L 0 := by
  change (∫ x, raw k L |x|)=_
  rw [integral_comp_abs,(one_side hk hL le_rfl).2]
  simp

def far (T : ℝ) : Set ℝ := {x:ℝ | T < |x|}

theorem far_measurable (T : ℝ) : MeasurableSet (far T) := by
  unfold far
  exact (isOpen_lt continuous_const continuous_abs).measurableSet

theorem profile_far {k T : ℝ} {L : ℝ × ℝ} (hk : 0<k) (hL : 0≤L.1 ∧ 0≤L.2) (hT : 0≤T) :
    (∫ x in far T,profile k L x)=2*Real.exp (-k*T)*tailA k L T := by
  rw [← integral_indicator (far_measurable T)]
  have h : (far T).indicator (profile k L) = fun x => (Ioi T).indicator (raw k L) |x| := by
    funext x
    by_cases hx : T < |x| <;> simp [far,Set.indicator,profile,raw,hx]
  rw [h,integral_comp_abs,setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,max_eq_right hT,
    (one_side hk hL hT).2]
  ring

def outside (T : ℝ) : Set (ℝ×ℝ) := {p:ℝ×ℝ | T < |p.1| ∨ T < |p.2|}
def product (k : ℝ) (L : ℝ × ℝ) (p : ℝ×ℝ) : ℝ := profile k L p.1*profile k L p.2

theorem outside_measurable (T : ℝ) : MeasurableSet (outside T) := by
  change MeasurableSet ({p:ℝ×ℝ | T < |p.1|} ∪ {p:ℝ×ℝ | T < |p.2|})
  exact (isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).measurableSet.union
    (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet

theorem product_integrable {k : ℝ} {L : ℝ × ℝ} (hk : 0<k) (hL : 0≤L.1 ∧ 0≤L.2) : Integrable (product k L) := by
  rw [Measure.volume_eq_prod]
  exact (profile_integrable hk hL).mul_prod (profile_integrable hk hL)

theorem outside_bound {k T : ℝ} {L : ℝ × ℝ} (hk : 0<k) (hL : 0≤L.1 ∧ 0≤L.2) (hT : 0≤T) :
    (∫ p in outside T, product k L p) ≤ 8*Real.exp (-k*T)*tailA k L 0*tailA k L T := by
  let left : Set (ℝ×ℝ) := far T ×ˢ univ
  let right : Set (ℝ×ℝ) := univ ×ˢ far T
  have hLeft : MeasurableSet left := (far_measurable _).prod MeasurableSet.univ
  have hRight : MeasurableSet right := MeasurableSet.univ.prod (far_measurable _)
  have hP := product_integrable hk hL
  have h :
      ∀ p, (outside T).indicator (product k L) p ≤
        left.indicator (product k L) p+right.indicator (product k L) p := by
    intro p
    have hp : 0≤product k L p := mul_nonneg (profile_nonneg hL _ _) (profile_nonneg hL _ _)
    by_cases hu : T < |p.1| <;> by_cases hv : T < |p.2| <;>
      simp [outside,left,right,far,indicator,hu,hv,hp]
  have hi := integral_mono (hP.indicator (outside_measurable T))
    ((hP.indicator hLeft).add (hP.indicator hRight)) h
  change (∫ p, (outside T).indicator (product k L) p) ≤
    (∫ p, left.indicator (product k L) p + right.indicator (product k L) p) at hi
  rw [integral_indicator (outside_measurable T),integral_add (hP.indicator hLeft) (hP.indicator hRight),
    integral_indicator hLeft,integral_indicator hRight] at hi
  have hleft : (∫ p in left,product k L p) =
      (∫ x in far T, profile k L x)*(∫ x,profile k L x) := by
    unfold left product
    rw [Measure.volume_eq_prod,setIntegral_prod_mul,setIntegral_univ]
  have hright : (∫ p in right,product k L p) =
      (∫ x, profile k L x)*(∫ x in far T,profile k L x) := by
    unfold right product
    rw [Measure.volume_eq_prod,setIntegral_prod_mul,setIntegral_univ]
  rw [hleft,hright,profile_far hk hL hT,profile_full hk hL] at hi
  exact hi.trans_eq (by ring)

end
end OneSidedOscTailMoment

open Complex Set MeasureTheory
open scoped Topology Classical
namespace OneSidedOscActualTail
noncomputable section
private def Anchor : Prop := ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
  ∀ s : ℂ, 1/2 < s.re → s.re ≤ 2 →
    let x := s.re-1/2
    χ.LFunction s ≠ 0 ∧
    ‖deriv χ.LFunction s / χ.LFunction s‖ ≤
      2 + 5*(3/2-x) + (3/(2*x)-1)*(4+Real.log ((q : ℝ)*(2+|s.im|))/2)

def point (η y : ℝ) : ℂ := ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I

private theorem point_re (η y : ℝ) : (point η y).re = 1/2+η := by
  simp [point,Complex.mul_re]

private theorem point_im (η y : ℝ) : (point η y).im = y := by
  simp [point,Complex.mul_im]

private theorem point_continuous (η : ℝ) : Continuous (point η) := by
  unfold point
  fun_prop

def sinc (x : ℝ) : ℝ :=
  if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))

def damp (x : ℝ) : ℂ := ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)

def Wbase (s t : ℂ) : ℂ := Complex.Gamma s * Complex.Gamma t /
  Complex.Gamma (s+t) * mellin damp (s+t)

private theorem selector_cast : damp = fun x : ℝ => (GouExactSelector.select x:ℂ) := by
  funext x
  have h : sinc x = Real.sinc (Real.pi*(x-1)) := by
    by_cases hx : x = 1
    · simp [sinc,hx]
    · rw [sinc,ite_eq_right hx,Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx))]
  simp only [damp,GouExactSelector.select,h]

private theorem gamma_on_line (η : ℝ) (hη : 0 < η) : Continuous (fun y => Complex.Gamma (point η y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have hG : DifferentiableAt ℂ Complex.Gamma (point η y) := by
    apply Complex.differentiableAt_Gamma
    intro n hn
    have hr := congrArg Complex.re hn
    simp only [point_re,Complex.neg_re,Complex.natCast_re] at hr
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact hG.continuousAt.comp (point_continuous η).continuousAt

private def phase (p : ℝ×ℝ) : ℂ := Complex.exp (-(DoubleMellinMix.freq p:ℂ)*Complex.I)
private def rate (v : ℝ) : ℂ := 20-(v:ℂ)*Complex.I
private theorem rate_re (v : ℝ) : (rate v).re=20 := by simp [rate]

open DoubleMellinMix in
private theorem measurableMixing : Measurable mixing := by
  have hF : Continuous (fun z : ℂ × (ℝ × ℝ) =>
      phase z.2 * (rate (freq z.2)) ^ (-z.1)) := by
    have hφ : Continuous (fun z : ℂ × (ℝ × ℝ) => phase z.2) := by
      unfold phase freq; fun_prop
    have hr : Continuous (fun z : ℂ × (ℝ × ℝ) => rate (freq z.2)) := by
      unfold rate freq; fun_prop
    exact hφ.mul (hr.cpow continuous_fst.neg (fun z => Or.inl (by rw [rate_re]; norm_num)))
  have hi := hF.stronglyMeasurable.integral_prod_right' (ν:=box)
  exact (stronglyMeasurable_const.mul hi).measurable

private theorem base_measurable (η : ℝ) (hη : 0 < η) :
    Measurable (fun p : ℝ × ℝ => Wbase (point η p.1) (point η p.2)) := by
  have hb (p : ℝ × ℝ) : 0 < (point η p.1+point η p.2).re := by
    simp only [Complex.add_re,point_re]
    linarith
  have hEq : (fun p : ℝ × ℝ => Wbase (point η p.1) (point η p.2)) =
      fun p => Complex.Gamma (point η p.1)*Complex.Gamma (point η p.2)*
        DoubleMellinMix.mixing (point η p.1 + point η p.2) := by
    funext p
    rw [Wbase, selector_cast, DoubleMellinMix.selector_split _ (hb p)]
    field_simp [Complex.Gamma_ne_zero_of_re_pos (hb p)]
  rw [hEq]
  exact (((gamma_on_line η hη).measurable.comp measurable_fst).mul
    ((gamma_on_line η hη).measurable.comp measurable_snd)).mul
    (measurableMixing.comp (((point_continuous η).comp continuous_fst).add
      ((point_continuous η).comp continuous_snd)).measurable)

private def W (s t : ℂ) : ℂ := Complex.Gamma (s+1/2)*Complex.Gamma (t+1/2) /
    Complex.Gamma (s+t+1)*mellin damp (s+t+1)

private theorem W_measurable (η : ℝ) (hη : 0<η) :
    Measurable (fun p : ℝ × ℝ => W (point η p.1) (point η p.2)) := by
  have hp (x : ℝ) : point (η+1/2) x = point η x+1/2 := by
    unfold point
    push_cast
    ring
  convert base_measurable (η+1/2) (by linarith) using 1
  funext p
  simp only [W,Wbase,hp]
  rw [show point η p.1+1/2+(point η p.2+1/2) = point η p.1+point η p.2+1 by ring]

private def k : ℝ := 5/4

private theorem k_pos : 0 < k := by norm_num [k]

private def amp (η : ℝ) := Real.exp 20 * (20:ℝ)^(-2-2*η)

private theorem amp_pos (η : ℝ) : 0 < amp η := by unfold amp; positivity

private theorem square_root_bound (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (1+2*Real.pi*x) ≤ 1+4*x := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) hx, sq_nonneg x]

private theorem exp_bound (u v : ℝ) :
    Real.exp (-(Real.pi/2)*(|u|+|v|)+Real.arctan (Real.pi/10)*|u+v|) ≤
      Real.exp (-k*|u|)*Real.exp (-k*|v|) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ha : 0 ≤ Real.arctan (Real.pi/10) := Real.arctan_nonneg.mpr (by positivity)
  have hθ := Real.arctan_le_self (show 0 ≤ Real.pi/10 by positivity)
  have hd : k ≤ Real.pi/2-Real.arctan (Real.pi/10) := by
    unfold k
    linarith [Real.pi_gt_d2]
  nlinarith [mul_nonneg ha (sub_nonneg.mpr (abs_add_le u v)),
    mul_nonneg (sub_nonneg.mpr hd) (add_nonneg (abs_nonneg u) (abs_nonneg v))]

private theorem W_bound (η u v : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1/16) :
    ‖W (point η u) (point η v)‖ ≤ amp η *
      ((1+|u|)*(1+4*|u|))*((1+|v|)*(1+4*|v|))*
      (Real.exp (-k*|u|)*Real.exp (-k*|v|)) := by
  have h := Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEnvelope (point η u) (point η v)
    (by rw [point_re]; linarith) (by rw [point_re]; linarith)
    (by rw [point_re]; linarith) (by rw [point_re]; linarith)
  change ‖W _ _‖ ≤ _ at h
  have hr : -((point η u+point η v).re+1) = -2-2*η := by simp only [Complex.add_re,point_re]; ring
  rw [hr,Complex.add_im,point_im,point_im] at h
  have hh (x : ℝ) : Real.sqrt (1+|x|^2) * Real.sqrt (1+2*Real.pi*|x|) ≤
      (1+|x|)*(1+4*|x|) := by
    apply mul_le_mul _ (square_root_bound _ (abs_nonneg _)) (Real.sqrt_nonneg _) (by positivity)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg x]
  apply h.trans
  apply mul_le_mul _ (exp_bound u v) (Real.exp_pos _).le (by positivity [amp_pos η])
  apply mul_le_mul _ (hh v) (by positivity) (by positivity [amp_pos η])
  exact mul_le_mul_of_nonneg_left (hh u) (amp_pos _).le

private def prim (q : ℕ) [NeZero q] :=
  Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)

private theorem prim_card (q : ℕ) [NeZero q] : (prim q).card ≤ q := by
  have h : (prim q).card ≤ Fintype.card (DirichletCharacter ℂ q) := Finset.card_le_univ _
  rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at h
  exact h.trans (Nat.totient_le q)

private def S (q : ℕ) [NeZero q] (s t : ℂ) :=
  ∑ χ ∈ prim q,
    χ (-1 : ZMod q) * (deriv χ.LFunction s / χ.LFunction s) *
      (deriv (χ⁻¹).LFunction t / (χ⁻¹).LFunction t)

private def L (q : ℕ) : ℝ := Real.log (2*(q:ℝ))

private theorem L_pos {q : ℕ} (hq : 3 ≤ q) : 0 < L q := by
  have h : (3:ℝ) ≤ q := by exact_mod_cast hq
  unfold L
  exact Real.log_pos (by linarith)

private theorem log_upper (q : ℕ) (hq : 3 ≤ q) (x : ℝ) (hx : 0 ≤ x) :
    Real.log ((q:ℝ)*(2+x)) ≤ L q+x/2 := by
  have hq3 : (3:ℝ) ≤ q := by exact_mod_cast hq
  rw [show (q:ℝ)*(2+x)=(2*(q:ℝ))*(1+x/2) by ring,
    Real.log_mul (by positivity) (by positivity)]
  unfold L
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1+x/2 by positivity)]

private def m (η : ℝ) := 3/(2*η)-1
private def a (η : ℝ) (q : ℕ) := 2+5*(3/2-η)+m η*(4+L q/2)
private def b (η : ℝ) := m η/4

private theorem mpos {η : ℝ} (h : 0<η) (h' : η ≤ 1/16) : 0 ≤ m η := by
  unfold m
  rw [sub_nonneg, le_div_iff₀ (by positivity)]
  linarith

private theorem coeff {η : ℝ} (h : 0<η) (h' : η ≤ 1/16) {q : ℕ} (hq : 3≤q) :
    0 ≤ a η q ∧ 0 ≤ b η := by
  have hm := mpos h h'
  have hL := L_pos hq
  have hs : 0 ≤ 3/2-η := by linarith
  constructor
  · unfold a; positivity
  · unfold b; positivity

private theorem line (hg : Anchor) (q : ℕ) [NeZero q] (hq : 3≤q)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) {η : ℝ}
    (hη : 0<η) (hη₁ : η≤1/16) (y : ℝ) :
    χ.LFunction (point η y) ≠ 0 ∧
      ‖deriv χ.LFunction (point η y)/χ.LFunction (point η y)‖ ≤ a η q+b η*|y| := by
  have h := hg q hq χ hp (point η y) (by rw [point_re]; linarith) (by rw [point_re]; linarith)
  dsimp only at h
  rw [point_re, show 1/2+η-1/2=η by ring, point_im] at h
  refine ⟨h.1,h.2.trans ?_⟩
  have hc := mul_nonneg (mpos hη hη₁) (sub_nonneg.mpr (log_upper q hq |y| (abs_nonneg y)))
  unfold a b
  change _ + m η * _ ≤ _
  linarith only [hc]

private theorem S_bound (hg : Anchor) (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1/16) (u v : ℝ) :
    ‖S q (point η u) (point η v)‖ ≤ (q:ℝ)*(a η q+b η*|u|)*(a η q+b η*|v|) := by
  obtain ⟨ha,hb⟩ := coeff hη hη₁ hq
  let F := (a η q+b η*|u|)*(a η q+b η*|v|)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  unfold S
  calc
    _ ≤ ∑ χ ∈ prim q, F := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro χ hχ
      have hp : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
      rw [norm_mul,norm_mul]
      exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
        (line hg q hq χ hp hη hη₁ u).2) (line hg q hq χ⁻¹ hp.inv hη hη₁ v).2 (norm_nonneg _) (by positivity)
    _ ≤ (q:ℝ)*F := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast prim_card q) hF
    _ = _ := by dsimp [F]; ring

private theorem log_ratio_cont (hg : Anchor) (q : ℕ) [NeZero q] (hq : 3≤q)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1/16) :
    Continuous (fun y : ℝ => deriv χ.LFunction (point η y) / χ.LFunction (point η y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  let s := point η y
  have hs : s.re=1/2+η := point_re η y
  have hne : s ≠ 1 := by
    intro he
    rw [he,Complex.one_re] at hs
    linarith
  have hL : χ.LFunction s ≠ 0 := (line hg q hq χ hp hη hη₁ y).1
  have ha : AnalyticAt ℂ χ.LFunction s := by
    have hdiff : DifferentiableOn ℂ χ.LFunction ({1}ᶜ : Set ℂ) := fun w hw =>
      (DirichletCharacter.differentiableAt_LFunction χ w (.inl hw)).differentiableWithinAt
    exact (hdiff.analyticOnNhd isOpen_compl_singleton) s hne
  exact (ha.deriv.div ha hL).continuousAt.comp (f:=point η) (point_continuous η).continuousAt

private theorem S_measurable (hg : Anchor) (q : ℕ) [NeZero q] (hq : 3≤q) {η : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1/16) :
    Measurable (fun p : ℝ × ℝ => S q (point η p.1) (point η p.2)) := by
  apply Continuous.measurable
  unfold S
  refine continuous_finsetSum _ ?_
  intro χ hχ
  have hp : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
  exact (((log_ratio_cont hg q hq χ hp hη hη₁).comp continuous_fst).const_mul _).mul
    ((log_ratio_cont hg q hq χ⁻¹ hp.inv hη hη₁).comp continuous_snd)

private def scale (η : ℝ) (q : ℕ) := amp η*(q:ℝ)

private def f (η : ℝ) (q : ℕ) [NeZero q] (p : ℝ × ℝ) :=
  W (point η p.1) (point η p.2) * S q (point η p.1) (point η p.2)

private theorem dominates (hg : Anchor) (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1/16) (p : ℝ × ℝ) :
    ‖f η q p‖ ≤ scale η q * OneSidedOscTailMoment.product k (a η q,b η) p := by
  have hL : 0 ≤ (a η q,b η).1 ∧ 0 ≤ (a η q,b η).2 := coeff hη hη₁ hq
  have hqR : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [f,norm_mul]
  refine (mul_le_mul (W_bound η p.1 p.2 hη hη₁) (S_bound hg q hq hη hη₁ p.1 p.2)
    (norm_nonneg _) (by positivity [amp_pos η])).trans_eq ?_
  unfold scale OneSidedOscTailMoment.product OneSidedOscTailMoment.profile OneSidedOscTailMoment.poly
  ring

theorem boxed (hg : Anchor) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1/16)
    (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    Integrable (f η q) ∧ ∀ T : ℝ, 0 ≤ T →
      (∫ p : ℝ × ℝ in OneSidedOscTailMoment.outside T, ‖f η q p‖) ≤
        8*Real.exp 20*(20:ℝ)^(-2-2*η)*(q:ℝ)*
          Real.exp (-k*T)*OneSidedOscTailMoment.tailA k (a η q,b η) 0*OneSidedOscTailMoment.tailA k (a η q,b η) T := by
  have hL : 0 ≤ (a η q,b η).1 ∧ 0 ≤ (a η q,b η).2 := coeff hη hη₁ hq
  have hqR : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hp := OneSidedOscTailMoment.product_integrable k_pos hL
  have hscale : 0 ≤ scale η q := by unfold scale; positivity [amp_pos η]
  have hdom := hp.const_mul (scale η q)
  have hm := (W_measurable η hη).mul (S_measurable hg q hq hη hη₁)
  have hf : Integrable (f η q) := hdom.mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (dominates hg q hq hη hη₁))
  refine ⟨hf,?_⟩
  intro T hT
  calc
    _ ≤ ∫ p in OneSidedOscTailMoment.outside T, scale η q * OneSidedOscTailMoment.product k (a η q,b η) p :=
      integral_mono hf.norm.integrableOn hdom.integrableOn (dominates hg q hq hη hη₁)
    _ = scale η q * (∫ p in OneSidedOscTailMoment.outside T, OneSidedOscTailMoment.product k (a η q,b η) p) :=
      integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (OneSidedOscTailMoment.outside_bound k_pos hL hT) hscale).trans_eq (by
        unfold scale amp
        ring)

end
end OneSidedOscActualTail

namespace OneSidedOscActualBudgets

theorem actual_tail_of_grh (hGRH : OneSidedOscGrhAnchored.GRH) : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let point := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let S := fun (q : ℕ) [NeZero q] (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q) * (deriv χ.LFunction s / χ.LFunction s) *
          (deriv (χ⁻¹).LFunction t / (χ⁻¹).LFunction t)
    let k : ℝ := 5/4
    let A := fun (a b x : ℝ) =>
      a/k + (5*a+b)*(x/k+1/k^2) +
      (4*a+5*b)*(x^2/k+2*x/k^2+2/k^3) +
      4*b*(x^3/k+3*x^2/k^2+6*x/k^3+6/k^4)
    ∀ (η : ℝ), 0 < η → η ≤ 1/16 → ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      let L := Real.log (2*(q : ℝ))
      let m := 3/(2*η)-1
      let a := 2+5*(3/2-η)+m*(4+L/2)
      let b := m/4
      let f := fun p : ℝ × ℝ => W (point η p.1) (point η p.2) *
        S q (point η p.1) (point η p.2)
      MeasureTheory.Integrable f ∧ ∀ T : ℝ, 0 ≤ T →
        (∫ p : ℝ × ℝ in {p : ℝ × ℝ | T < |p.1| ∨ T < |p.2|}, ‖f p‖) ≤
          8 * Real.exp 20 * (20 : ℝ)^(-2-2*η) * (q : ℝ) *
            Real.exp (-k*T) * A a b 0 * A a b T) := by
  dsimp only
  intro η hη hη₁ q _ hq
  exact OneSidedOscActualTail.boxed
    (fun q _ hq χ hp s hs hs2 => OneSidedOscGrhAnchored.bound hGRH hq χ hp s hs hs2)
    hη hη₁ q hq

theorem shortened_exterior_of_grh (hGRH : OneSidedOscGrhAnchored.GRH) : (by
  classical
  exact
    let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let K := fun (q : ℕ) (s t : ℂ) =>
      ζq q (2-s-t) * ζq q (s+t) * Aq q (1-t) (1-s) s t /
        (∏ p ∈ q.primeFactors, (1-1/(p : ℂ)))^2
    let B := fun (q : ℕ) (δ : ℝ) => 20 * ∏ p ∈ q.primeFactors,
      (1+(p : ℝ)^(-1+δ))*(1+(p : ℝ)^(-1-δ))/(1-1/(p : ℝ))^2
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let X := fun (q e : ℕ) (s : ℂ) => ((q : ℂ)/(Real.pi : ℂ))^(1/2-s) *
      Complex.Gamma ((1-s+(e : ℂ))/2) / Complex.Gamma ((s+(e : ℂ))/2)
    let point := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let S := fun (q : ℕ) [NeZero q] (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q) * (deriv χ.LFunction s / χ.LFunction s) *
          (deriv (χ⁻¹).LFunction t / (χ⁻¹).LFunction t)
    let num := fun (q : ℕ) [NeZero q] (e : ℕ) =>
      (Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
        χ.IsPrimitive ∧ χ (-1 : ZMod q) = (-1 : ℂ)^e)).card
    let exterior := fun (q : ℕ) [NeZero q] (η : ℝ) =>
      let T := 30*Real.log (2*(q : ℝ))+60
      ∫ p : ℝ × ℝ in {p : ℝ × ℝ | T < |p.1| ∨ T < |p.2|},
        let s := point η p.1
        let t := point η p.2
        ‖W s t * S q s t‖ +
        ‖W s t * ((num q 0 : ℂ)*X q 0 s*X q 0 t -
          (num q 1 : ℂ)*X q 1 s*X q 1 t) * K q s t‖
    ∀ η : ℝ, 0 < η → η ≤ 1/16 → ∀ N : ℕ, 4000000000000000000 ≤ N →
      let D := N.divisors.filter (fun q => 3 ≤ q)
      (N : ℝ)^(2*η) / (N.totient : ℝ) *
        (∑ q ∈ D, if hq : q = 0 then 0 else
          @exterior q ⟨hq⟩ η) ≤ (2 : ℝ)^(-90 : ℝ)/η^2) :=
  ShortCutAssembly.assemble
    (actual_tail_of_grh hGRH)
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinReflectedTail
    Conjectures.Goldbach.AlpogeRouteWeightedConductorBudget

theorem finite_actual_budget_of_grh (hGRH : OneSidedOscGrhAnchored.GRH) : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let point := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let S := fun (q : ℕ) [NeZero q] (s t : ℂ) =>
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q) * (deriv χ.LFunction s / χ.LFunction s) *
          (deriv (χ⁻¹).LFunction t / (χ⁻¹).LFunction t)
    ∀ N : ℕ, 4000000000000000000 ≤ N →
      let η : ℝ := 1/32
      let mass := fun (q : ℕ) [NeZero q] =>
        ∫ p : ℝ × ℝ, ‖W (point η p.1) (point η p.2)*S q (point η p.1) (point η p.2)‖
      let Q := N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24)
      (N : ℝ)^(2*η)/((N.totient : ℝ)*(2*Real.pi)^2) *
        (∑ q ∈ Q, if hq : q = 0 then 0 else @mass q ⟨hq⟩) ≤ 1/80) :=
  FiniteActualBudget.assemble (actual_tail_of_grh hGRH)

end OneSidedOscActualBudgets
