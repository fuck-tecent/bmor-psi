import Mathlib
/- Cubic two-strip integration from SqrtMellinActualTail (0d063621), derived from PolyTail by dts0, 58663e27, Apache-2.0. -/
open Set Filter MeasureTheory
open scoped Topology

namespace AnchorExteriorMoment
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
end AnchorExteriorMoment
