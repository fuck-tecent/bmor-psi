import Mathlib

/- The one-dimensional antiderivative and the two-strip argument adapt our
reflected-exterior proof, Dts0, to the quadratic polynomial. -/

open Set Filter MeasureTheory
open scoped Topology

namespace BLogTail
noncomputable section

def poly (L x : ℝ) : ℝ := L+(4*L+1/2)*x+2*x^2

def tailA (k L x : ℝ) : ℝ := poly L x/k + (4*L+1/2+4*x)/k^2 + 4/k^3

def profile (k L x : ℝ) : ℝ := poly L |x| * Real.exp (-k*|x|)

private def raw (k L x : ℝ) : ℝ := poly L x * Real.exp (-k*x)

private def anti (k L x : ℝ) : ℝ := -(Real.exp (-k*x)*tailA k L x)

private theorem deriv_anti {k : ℝ} (hk : 0<k) (L x : ℝ) :
    HasDerivAt (anti k L) (raw k L x) x := by
  have he := ((hasDerivAt_id x).const_mul (-k)).exp
  have hp₀ := ((hasDerivAt_id x).const_mul (4*L+1/2)).const_add L
  have hp₁ := ((hasDerivAt_id x).pow 2).const_mul 2
  have hp : HasDerivAt (poly L) (4*L+1/2+4*x) x := by
    convert hp₀.add hp₁ using 1
    · funext t; unfold poly; simp
    · simp; ring
  have hq := ((hasDerivAt_id x).const_mul 4).const_add (4*L+1/2)
  have ha : HasDerivAt (tailA k L) ((4*L+1/2+4*x)/k + 4/k^2) x := by
    convert ((hp.div_const k).add (hq.div_const (k^2))).const_add (4/k^3) using 1
    · funext t; unfold tailA; simp; ring
    · simp
  have hx := (he.mul ha).neg
  convert hx using 1
  · rfl
  · unfold raw tailA
    dsimp
    field_simp [hk.ne']
    ring

private theorem anti_tendsto {k : ℝ} (hk : 0<k) (L : ℝ) :
    Tendsto (anti k L) atTop (𝓝 0) := by
  have he : Tendsto (fun x:ℝ => Real.exp (-k*x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 k hk
  have hx : Tendsto (fun x:ℝ => x*Real.exp (-k*x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 k hk
  have hx₂ : Tendsto (fun x:ℝ => x^2*Real.exp (-k*x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_two] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 k hk
  let a := -2/k
  let b := -(4*L+1/2)/k-4/k^2
  let c := -L/k-(4*L+1/2)/k^2-4/k^3
  have hh := ((hx₂.const_mul a).add (hx.const_mul b)).add (he.const_mul c)
  have hp : Tendsto (fun x:ℝ => a*(x^2*Real.exp (-k*x)) + b*(x*Real.exp (-k*x)) +
    c*Real.exp (-k*x)) atTop (𝓝 (0:ℝ)) := by simpa using hh
  convert hp using 1
  funext x
  unfold anti tailA poly a b c
  ring

theorem poly_nonneg {L x : ℝ} (hL : 0≤L) (hx : 0≤x) : 0≤poly L x := by
  unfold poly
  positivity

private theorem raw_nonneg (k : ℝ) {L x : ℝ} (hL : 0≤L) (hx : 0≤x) : 0≤raw k L x :=
  mul_nonneg (poly_nonneg hL hx) (Real.exp_pos _).le

private theorem one_side {k L T : ℝ} (hk : 0<k) (hL : 0≤L) (hT : 0≤T) :
    IntegrableOn (raw k L) (Ioi T) ∧ (∫ x in Ioi T,raw k L x)=Real.exp (-k*T)*tailA k L T := by
  have h := integrableOn_Ioi_deriv_of_nonneg' (a:=T) (fun x _=>deriv_anti hk L x)
    (fun x hx=>raw_nonneg k hL (hT.trans (mem_Ioi.mp hx).le)) (anti_tendsto hk L)
  refine ⟨h,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _=>deriv_anti hk L x) h (anti_tendsto hk L)]
  simp [anti]

theorem profile_integrable {k L : ℝ} (hk : 0<k) (hL : 0≤L) : Integrable (profile k L) := by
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

theorem profile_nonneg {L : ℝ} (hL : 0≤L) (k x : ℝ) : 0≤profile k L x :=
  raw_nonneg k hL (abs_nonneg x)

theorem profile_full {k L : ℝ} (hk : 0<k) (hL : 0≤L) : (∫ x,profile k L x)=2*tailA k L 0 := by
  change (∫ x, raw k L |x|)=_
  rw [integral_comp_abs,(one_side hk hL le_rfl).2]
  simp

def far (T : ℝ) : Set ℝ := {x:ℝ | T < |x|}

theorem far_measurable (T : ℝ) : MeasurableSet (far T) := by
  unfold far
  exact (isOpen_lt continuous_const continuous_abs).measurableSet

theorem profile_far {k L T : ℝ} (hk : 0<k) (hL : 0≤L) (hT : 0≤T) :
    (∫ x in far T,profile k L x)=2*Real.exp (-k*T)*tailA k L T := by
  rw [← integral_indicator (far_measurable T)]
  have h : (far T).indicator (profile k L) = fun x => (Ioi T).indicator (raw k L) |x| := by
    funext x
    by_cases hx : T < |x| <;> simp [far,Set.indicator,profile,raw,hx]
  rw [h,integral_comp_abs,setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,max_eq_right hT,
    (one_side hk hL hT).2]
  ring

def outside (T : ℝ) : Set (ℝ×ℝ) := {p:ℝ×ℝ | T < |p.1| ∨ T < |p.2|}
def product (k L : ℝ) (p : ℝ×ℝ) : ℝ := profile k L p.1*profile k L p.2

theorem outside_measurable (T : ℝ) : MeasurableSet (outside T) := by
  change MeasurableSet ({p:ℝ×ℝ | T < |p.1|} ∪ {p:ℝ×ℝ | T < |p.2|})
  exact (isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).measurableSet.union
    (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet

theorem product_integrable {k L : ℝ} (hk : 0<k) (hL : 0≤L) : Integrable (product k L) := by
  rw [Measure.volume_eq_prod]
  exact (profile_integrable hk hL).mul_prod (profile_integrable hk hL)

theorem outside_bound {k L T : ℝ} (hk : 0<k) (hL : 0≤L) (hT : 0≤T) :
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
end BLogTail
