import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.AxisMoments
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.SieveMarginal
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceEngine

section PartPriceAxisTransport

namespace Tri.Price

open Set MeasureTheory Filter intervalIntegral Tri.Bary
open scoped ENNReal

noncomputable section

def unitVolume : Measure ℝ := volume.restrict (Icc 0 1)

def normalizeAxis (a b x : ℝ) : ℝ := (x-a)/(b-a)

theorem normalizeAxis_measurable (a b : ℝ) : Measurable (normalizeAxis a b) := by
  unfold normalizeAxis
  fun_prop

theorem normalizeAxis_comp (a b x : ℝ) (h : a < b) :
    a+(b-a)*normalizeAxis a b x = x := by
  unfold normalizeAxis
  field_simp [show b-a ≠ 0 by linarith]
  ring

theorem map_normalizeAxis_volume {a b : ℝ} (h : a < b) :
    Measure.map (normalizeAxis a b) (volume.restrict (Icc a b)) =
      ENNReal.ofReal (b-a) • unitVolume := by
  have hd : 0 < b-a := sub_pos.mpr h
  have hpre : normalizeAxis a b ⁻¹' Icc 0 1 = Icc a b := by
    ext x
    change (0 ≤ (x-a)/(b-a) ∧ (x-a)/(b-a) ≤ 1) ↔ (a ≤ x ∧ x ≤ b)
    rw [div_nonneg_iff, div_le_iff₀ hd]
    simp only [one_mul]
    constructor
    · rintro ⟨h1,h2⟩
      rcases h1 with h1 | h1
      · constructor <;> linarith only [h1.1, h2]
      · exact False.elim (hd.not_ge h1.2)
    · rintro ⟨h1,h2⟩
      exact ⟨Or.inl ⟨by linarith, hd.le⟩, by linarith⟩
  rw [← hpre, ← Measure.restrict_map (normalizeAxis_measurable a b) measurableSet_Icc]
  have he : normalizeAxis a b = (fun t : ℝ => (b-a)⁻¹*t) ∘ (fun t => t+(-a)) := by
    funext x
    simp [normalizeAxis, sub_eq_add_neg, div_eq_mul_inv, mul_comm]
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), map_add_right_eq_self,
    Real.map_volume_mul_left (inv_ne_zero hd.ne'), inv_inv, abs_of_pos hd, Measure.restrict_smul]
  rfl

private theorem integral_unitVolume (f : ℝ → ℝ) :
    (∫ t, f t ∂unitVolume) = ∫ t in (0:ℝ)..1, f t := by
  unfold unitVolume
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

def affineDensity (a b t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (a+b*t)

theorem affineDensity_measurable (a b : ℝ) : Measurable (affineDensity a b) := by
  unfold affineDensity
  fun_prop

theorem map_normalizeAxis_density {a b : ℝ} (h : a < b) (c d : ℝ) :
    Measure.map (normalizeAxis a b) ((volume.restrict (Icc a b)).withDensity (affineDensity c d)) =
      ENNReal.ofReal (b-a) • unitVolume.withDensity (affineDensity (c+d*a) (d*(b-a))) := by
  let T := normalizeAxis a b
  let V := volume.restrict (Icc a b)
  have hT : Measurable T := normalizeAxis_measurable a b
  have hmap : Measure.map T V = ENNReal.ofReal (b-a) • unitVolume := map_normalizeAxis_volume h
  rw [← withDensity_smul_measure, ← hmap]
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs,
    Measure.restrict_map hT hs, lintegral_map (affineDensity_measurable _ _) hT]
  apply lintegral_congr
  intro x
  unfold affineDensity
  congr 1
  have he := normalizeAxis_comp a b x h
  change a+(b-a)*T x = x at he
  calc
    c+d*x = c+d*(a+(b-a)*T x) := congrArg (fun y => c+d*y) he.symm
    _ = _ := by ring

theorem integral_affine_axis (a b : ℝ)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ a+b*t) (f : ℝ → ℝ) :
    (∫ t, f t ∂(unitVolume.withDensity (affineDensity a b))) =
      ∫ t in (0:ℝ)..1, (a+b*t)*f t := by
  rw [integral_withDensity_eq_integral_toReal_smul (affineDensity_measurable a b)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f, ← integral_unitVolume]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc (μ := volume) (s := Icc (0:ℝ) 1)]
    with t ht
  rw [affineDensity, ENNReal.toReal_ofReal (hn t ht), smul_eq_mul]

def affineAxis (a b : ℝ) (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ a+b*t)
    (hm : a+b/2 = 1) : Bary.AxisLaw where
  measure := unitVolume.withDensity (affineDensity a b)
  probability := by
    apply isProbabilityMeasure_iff_real.mpr
    rw [← show (∫ _ : ℝ, (1 : ℝ) ∂(unitVolume.withDensity (affineDensity a b))) =
      (unitVolume.withDensity (affineDensity a b)).real univ by
        rw [MeasureTheory.integral_const, smul_eq_mul, mul_one]]
    rw [integral_affine_axis a b hn]
    simpa only [mul_one] using (fourth_linear_density_moments a b).1.trans hm
  unit_ae := by
    apply (ae_restrict_mem measurableSet_Icc (μ := volume) (s := Icc (0:ℝ) 1)).filter_mono
    exact Measure.ae_mono' (withDensity_absolutelyContinuous _ _)

theorem affineAxis_mean (a b : ℝ) (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ a+b*t)
    (hm : a+b/2 = 1) : (affineAxis a b hn hm).mean = a/2+b/3 := by
  change (∫ t, (t : ℝ) ∂(unitVolume.withDensity (affineDensity a b))) = _
  simpa [integral_affine_axis a b hn, mul_comm] using (fourth_linear_density_moments a b).2.1

theorem affineAxis_variance (a b : ℝ) (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ a+b*t)
    (hm : a+b/2 = 1) : (affineAxis a b hn hm).VarianceBound (1/3) := by
  let A := affineAxis a b hn hm
  let m := A.mean
  have hs : (∫ t, t*(1-t) ∂A.measure) = 1/6 := by
    change (∫ t, t*(1-t) ∂(unitVolume.withDensity (affineDensity a b))) = _
    rw [integral_affine_axis a b hn]
    have hh := (fourth_linear_density_moments a b).2.2
    rw [hm] at hh
    simpa only [mul_comm (a+_)] using hh
  have h1 : Integrable (fun t : ℝ => t*(1-t)) A.measure :=
    A.integrable_continuousOn (by fun_prop)
  have h2 : Integrable (fun t : ℝ => (1-2*m)*t) A.measure := A.integrable_id.const_mul _
  have h3 : Integrable (fun _ : ℝ => m^2) A.measure := integrable_const _
  have hv : (∫ t, (t-m)^2 ∂A.measure) = m*(1-m)-1/6 := by
    have hh (t : ℝ) : (t-m)^2 = (1-2*m)*t+m^2-t*(1-t) := by ring
    simp_rw [hh]
    have h23 : Integrable (fun t : ℝ => (1-2*m)*t+m^2) A.measure := h2.add h3
    rw [integral_sub h23 h1, integral_add h2 h3, MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
      probReal_univ, one_smul, hs]
    change (1-2*m)*m+m^2-1/6 = _
    ring
  change (∫ t, (t-m)^2 ∂A.measure) ≤ 1/3*m*(1-m)
  rw [hv]
  nlinarith [sq_nonneg (m-1/2)]

def uniformAxis : Bary.AxisLaw := affineAxis 1 0 (by simp) (by norm_num)

theorem uniformAxis_measure : uniformAxis.measure = unitVolume := by
  change unitVolume.withDensity (affineDensity 1 0) = unitVolume
  rw [show affineDensity 1 0 = (fun _ => (1 : ℝ≥0∞)) by
    funext t
    norm_num [affineDensity], withDensity_const, one_smul]

theorem uniformAxis_mean : uniformAxis.mean = 1/2 := by
  rw [uniformAxis, affineAxis_mean]
  norm_num

theorem uniformAxis_variance : uniformAxis.VarianceBound (1/3) :=
  affineAxis_variance _ _ _ _

end
end Tri.Price

end PartPriceAxisTransport

section PartOuterBaryIntegral

open MeasureTheory Filter Finset
open scoped ENNReal

namespace Tri.Bary

noncomputable section

theorem LawGrid.average_interpolate {n : ℕ} (G : LawGrid n) (f : Vertex n → ℝ) :
    G.average (interpolate n f) = interpolate n f G.mean := by
  induction G with
  | empty =>
    change (∫ t, interpolate 0 f t ∂Measure.dirac ()) = f ()
    simp [interpolate]
  | @add n A G ih =>
    let l := fun v : Vertex n => f (false,v)
    let r := fun v : Vertex n => f (true,v)
    let g := fun v : Vertex n => blend A.mean (l v) (r v)
    rw [LawGrid.average_add_axis A G _ (interpolate_continuous (n+1) f).continuousOn]
    calc
      _ = G.average (fun s => blend A.mean (interpolate n l s) (interpolate n r s)) := by
        unfold LawGrid.average
        exact integral_congr_ae (Eventually.of_forall fun s => A.average_blend (interpolate n l s) (interpolate n r s))
      _ = G.average (interpolate n g) := by
        unfold LawGrid.average
        exact integral_congr_ae (Eventually.of_forall fun s => (interpolate_blend n A.mean l r s).symm)
      _ = interpolate n g G.mean := ih g
      _ = _ := interpolate_blend n A.mean l r G.mean

theorem LawGrid.average_interp_sq_le {n : ℕ} (G : LawGrid n) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hG : G.VarianceBounds r) (f : Vertex n → ℝ) (c : ℝ) :
    G.average (fun x => (interpolate n f x-c)^2) ≤
      r*interpolate n (fun v => (f v-c)^2) G.mean+(1-r)*(interpolate n f G.mean-c)^2 := by
  induction G generalizing c with
  | empty =>
    change (∫ t, (interpolate 0 f t-c)^2 ∂Measure.dirac ()) ≤ _
    simp only [interpolate,integral_const,probReal_univ,one_smul,LawGrid.mean]
    exact le_of_eq (by ring)
  | @add n A G ih =>
    obtain ⟨hA,hG⟩ := hG
    let left := fun v : Vertex n => f (false,v)
    let right := fun v : Vertex n => f (true,v)
    let mid := fun v : Vertex n => blend A.mean (left v) (right v)
    let diff := fun v : Vertex n => right v-left v
    let L := fun x : Coordinate n => (interpolate n mid x-c)^2
    let R := fun x : Coordinate n => (interpolate n diff x)^2
    let L₀ := interpolate n (fun v => (mid v-c)^2) G.mean
    let R₀ := interpolate n (fun v => (diff v)^2) G.mean
    let P := (interpolate n mid G.mean-c)^2
    let α := A.mean*(1-A.mean)
    have hμ := A.mean_in_unit
    have hα : 0 ≤ α := mul_nonneg hμ.1 (sub_nonneg.mpr hμ.2)
    have hA' : A.variance ≤ r*α := by
      unfold α
      simpa only [AxisLaw.VarianceBound,mul_assoc] using hA
    have hLeft : G.average L ≤ r*L₀+(1-r)*P := ih hG mid c
    have hRight₀ : G.average R ≤ r*R₀+(1-r)*(interpolate n diff G.mean)^2 := by
      simpa only [sub_zero,R,R₀] using (ih hG diff 0)
    have hJ : (interpolate n diff G.mean)^2 ≤ R₀ := by
      simpa only [sub_zero,R₀] using interpolate_sq_le G.mean_unit diff 0
    have hRight : G.average R ≤ R₀ := by
      refine hRight₀.trans ?_
      have h := mul_le_mul_of_nonneg_left hJ (sub_nonneg.mpr hr₁)
      linarith only [h]
    have hR_nonneg : 0 ≤ G.average R := integral_nonneg (fun _ => sq_nonneg _)
    have hac (x : Coordinate n) :
        A.average (fun t => (interpolate (n+1) f (t,x)-c)^2) = L x+A.variance*R x := by
      change A.average (fun t => (blend t (interpolate n left x) (interpolate n right x)-c)^2) = _
      rw [A.average_sq_blend]
      unfold L R mid diff
      rw [interpolate_blend,interpolate_sub]
    have hIdeal : interpolate (n+1) (fun v => (f v-c)^2) (LawGrid.add A G).mean = L₀+α*R₀ := by
      change blend A.mean (interpolate n (fun v => (left v-c)^2) G.mean)
        (interpolate n (fun v => (right v-c)^2) G.mean) = _
      rw [← interpolate_blend]
      have he : (fun v : Vertex n => blend A.mean ((left v-c)^2) ((right v-c)^2)) =
          fun v => (mid v-c)^2+α*(diff v)^2 := by
        funext v
        exact blend_sq _ _ _ _
      rw [he,interpolate_add,interpolate_mul]
    have hMid : (interpolate (n+1) f (LawGrid.add A G).mean-c)^2 = P := by
      change (blend A.mean (interpolate n left G.mean) (interpolate n right G.mean)-c)^2 = _
      unfold P mid
      rw [interpolate_blend]
    have hfc : Continuous (fun x => (interpolate (n+1) f x-c)^2) :=
      ((interpolate_continuous _ _).sub continuous_const).pow 2
    have hli : Integrable L G.measure := G.integrable_continuousOn
      (((interpolate_continuous n mid).sub continuous_const).pow 2).continuousOn
    have hri : Integrable R G.measure := G.integrable_continuousOn
      ((interpolate_continuous n diff).pow 2).continuousOn
    rw [hIdeal,hMid,LawGrid.average_add_axis A G _ hfc.continuousOn]
    calc
      _ = G.average (fun x => L x+A.variance*R x) := by
        unfold LawGrid.average
        exact integral_congr_ae (Eventually.of_forall hac)
      _ = G.average L+A.variance*G.average R := by
        unfold LawGrid.average
        rw [integral_add hli (hri.const_mul _),integral_const_mul]
      _ ≤ (r*L₀+(1-r)*P)+(r*α)*R₀ :=
        by exact add_le_add hLeft (mul_le_mul hA' hRight hR_nonneg (mul_nonneg hr₀ hα))
      _ = _ := by ring

theorem LawGrid.interp_variance_le {n : ℕ} (G : LawGrid n) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hG : G.VarianceBounds r) (f : Vertex n → ℝ) :
    G.average (fun x => (interpolate n f x-G.average (interpolate n f))^2) ≤
      r*interpolate n (fun v => (f v-G.average (interpolate n f))^2) G.mean := by
  rw [G.average_interpolate]
  simpa only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] using
    G.average_interp_sq_le hr₀ hr₁ hG f (interpolate n f G.mean)

end
end Tri.Bary

end PartOuterBaryIntegral

section PartOuterBaryIntegralProduct

open MeasureTheory Filter Finset Real
open scoped ENNReal

namespace Tri.Bary

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integral_abs_product_cauchy {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, |f x| * |g x| ∂μ) ≤ sqrt (∫ x, (f x)^2 ∂μ)*sqrt (∫ x, (g x)^2 ∂μ) := by
  have h2 : (2:ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hf' : MemLp f (ENNReal.ofReal (2:ℝ)) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2:ℝ)) μ := by simpa using hg
  have h := integral_mul_norm_le_Lp_mul_Lq h2 hf' hg'
  simpa only [Real.norm_eq_abs,Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] using h

theorem integral_product_cauchy {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x*g x ∂μ) ≤ sqrt (∫ x, (f x)^2 ∂μ)*sqrt (∫ x, (g x)^2 ∂μ) := by
  have hi : Integrable (fun x => f x*g x) μ := hf.integrable_mul hg
  have hi' : Integrable (fun x => |f x| * |g x|) μ := by
    simpa only [Real.norm_eq_abs,abs_mul] using hi.norm
  refine (integral_mono hi hi' (fun x => ?_)).trans (integral_abs_product_cauchy hf hg)
  rw [← abs_mul]
  exact le_abs_self _

variable [IsProbabilityMeasure μ]

def expectation (μ : Measure Ω) (f : Ω → ℝ) : ℝ := ∫ x, f x ∂μ

theorem expectation_const (c : ℝ) : expectation μ (fun _ => c) = c := by
  simp only [expectation,integral_const,probReal_univ,one_smul]

theorem expectation_sq_shift {f : Ω → ℝ} (hf : MemLp f 2 μ) (a : ℝ) :
    expectation μ (fun x => (f x-a)^2) =
      expectation μ (fun x => (f x-expectation μ f)^2)+(expectation μ f-a)^2 := by
  let m := expectation μ f
  let g := fun x => f x-m
  have hfi := hf.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hgi : Integrable g μ := hfi.sub (integrable_const _)
  have hg : MemLp g 2 μ := hf.sub (memLp_const _)
  have hz : expectation μ g = 0 := by
    unfold expectation g
    rw [integral_sub hfi (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_self m
  have he : (fun x => (f x-a)^2) = fun x => (g x)^2+2*(m-a)*g x+(m-a)^2 := by
    funext x
    unfold g
    ring
  rw [he]
  unfold expectation at hz ⊢
  rw [integral_add (f := fun x => (g x)^2+2*(m-a)*g x) (g := fun _ => (m-a)^2)
      (hg.integrable_sq.add (hgi.const_mul _)) (integrable_const _),
    integral_add (f := fun x => (g x)^2) (g := fun x => 2*(m-a)*g x)
      hg.integrable_sq (hgi.const_mul _),integral_const_mul,hz,mul_zero,add_zero,
    integral_const,probReal_univ,one_smul]
  rfl

theorem expectation_product_center {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    expectation μ (fun x => f x*g x) = expectation μ f*expectation μ g+
      expectation μ (fun x => (f x-expectation μ f)*(g x-expectation μ g)) := by
  let a := expectation μ f
  let b := expectation μ g
  let h := fun x => (f x-a)*(g x-b)
  have hfi := hf.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hgi := hg.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hi : Integrable h μ := (hf.sub (memLp_const _)).integrable_mul (hg.sub (memLp_const _))
  have he : (fun x => f x*g x) = fun x => (h x+(b*f x+a*g x))-a*b := by
    funext x
    unfold h
    ring
  rw [he]
  unfold expectation
  rw [integral_sub (f := fun x => h x+(b*f x+a*g x)) (g := fun _ => a*b)
      (hi.add ((hfi.const_mul _).add (hgi.const_mul _))) (integrable_const _),
    integral_add (f := h) (g := fun x => b*f x+a*g x) hi ((hfi.const_mul _).add (hgi.const_mul _)),
    integral_add (f := fun x => b*f x) (g := fun x => a*g x) (hfi.const_mul _) (hgi.const_mul _),
    integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul]
  change (∫ x,h x ∂μ)+(b*a+a*b)-a*b = a*b+(∫ x,h x ∂μ)
  ring

theorem expectation_product_le {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (a b : ℝ) :
    expectation μ (fun x => f x*g x) ≤ expectation μ f*expectation μ g+
      sqrt (expectation μ (fun x => (f x-a)^2))*sqrt (expectation μ (fun x => (g x-b)^2)) := by
  rw [expectation_product_center hf hg]
  apply add_le_add le_rfl
  have hf' : MemLp (fun x => f x-expectation μ f) 2 μ := hf.sub (memLp_const _)
  have hg' : MemLp (fun x => g x-expectation μ g) 2 μ := hg.sub (memLp_const _)
  refine (integral_product_cauchy hf' hg').trans ?_
  have h (v : Ω → ℝ) (hv : MemLp v 2 μ) (z : ℝ) :
      expectation μ (fun x => (v x-expectation μ v)^2) ≤ expectation μ (fun x => (v x-z)^2) := by
    rw [expectation_sq_shift hv z]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact mul_le_mul (sqrt_le_sqrt (h f hf a)) (sqrt_le_sqrt (h g hg b)) (sqrt_nonneg _) (sqrt_nonneg _)

theorem expectation_product_le_of_bounds {f g : Ω → ℝ} (hfLp : MemLp f 2 μ) (hgLp : MemLp g 2 μ)
    {a b A B ma mb ra rb : ℝ} (hf : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ A)
    (hg : ∀ᵐ x ∂μ, 0 ≤ g x ∧ g x ≤ B) (hfa : expectation μ f ≤ ma) (hgb : expectation μ g ≤ mb)
    (hra : sqrt (expectation μ (fun x => (f x-a)^2)) ≤ ra)
    (hrb : sqrt (expectation μ (fun x => (g x-b)^2)) ≤ rb) :
    expectation μ (fun x => f x*g x) ≤ min (A*mb) (min (ma*B) (ma*mb+ra*rb)) := by
  have hfi := hfLp.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hgi := hgLp.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hab : Integrable (fun x => f x*g x) μ := hfLp.integrable_mul hgLp
  have hf₀ : 0 ≤ expectation μ f := integral_nonneg_of_ae (hf.mono fun _ h => h.1)
  have hg₀ : 0 ≤ expectation μ g := integral_nonneg_of_ae (hg.mono fun _ h => h.1)
  have hA : 0 ≤ A := by
    rw [← expectation_const (μ := μ) A]
    exact hf₀.trans (integral_mono_ae hfi (integrable_const _) (hf.mono fun _ h => h.2))
  have hB : 0 ≤ B := by
    rw [← expectation_const (μ := μ) B]
    exact hg₀.trans (integral_mono_ae hgi (integrable_const _) (hg.mono fun _ h => h.2))
  have one : expectation μ (fun x => f x*g x) ≤ A*mb := by
    have h := integral_mono_ae hab (hgi.const_mul A) (show (fun x => f x*g x) ≤ᵐ[μ] (fun x => A*g x) by
      filter_upwards [hf,hg] with x hx hy
      exact mul_le_mul_of_nonneg_right hx.2 hy.1)
    rw [integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hgb hA)
  have two : expectation μ (fun x => f x*g x) ≤ ma*B := by
    have h := integral_mono_ae hab (hfi.const_mul B) (show (fun x => f x*g x) ≤ᵐ[μ] (fun x => B*f x) by
      filter_upwards [hf,hg] with x hx hy
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left hy.2 hx.1)
    rw [integral_const_mul,mul_comm B] at h
    exact h.trans (mul_le_mul_of_nonneg_right hfa hB)
  have three : expectation μ (fun x => f x*g x) ≤ ma*mb+ra*rb :=
    (expectation_product_le hfLp hgLp a b).trans (add_le_add (mul_le_mul hfa hgb hg₀ (hf₀.trans hfa))
      (mul_le_mul hra hrb (sqrt_nonneg _) ((sqrt_nonneg _).trans hra)))
  exact le_min one (le_min two three)

end
end Tri.Bary

end PartOuterBaryIntegralProduct

section PartPriceJointMoments

namespace Tri.Price

open MeasureTheory Real Tri.Bary

noncomputable section

/-- Directed, scaled first moment and root mean square bounds for a nonnegative factor. -/
structure JointMoments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ)
    (meanCharge rmsCharge : ℕ) : Prop where
  memLp : MemLp f 2 μ
  nonneg : 0 ≤ᵐ[μ] f
  mean : expectation μ f ≤ (meanCharge:ℝ)/unit
  radius : ∃ c : ℝ, sqrt (expectation μ (fun x => (f x-c)^2)) ≤ (rmsCharge:ℝ)/unit

theorem JointMoments.product {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : Ω → ℝ} {aM aS bM bS : ℕ}
    (hA : JointMoments μ A aM aS) (hB : JointMoments μ B bM bS) :
    expectation μ (fun x => A x*B x) ≤ ((aM*bM+aS*bS:ℕ):ℝ)/(unit:ℝ)^2 := by
  obtain ⟨a,ha⟩ := hA.radius
  obtain ⟨b,hb⟩ := hB.radius
  have h := expectation_product_le hA.memLp hB.memLp a b
  have hUnit : 0 < (unit:ℝ) := by norm_num [unit]
  have hMean := mul_le_mul hA.mean hB.mean (integral_nonneg_of_ae hB.nonneg)
    (div_nonneg (Nat.cast_nonneg _) hUnit.le)
  have hRad := mul_le_mul ha hb (sqrt_nonneg _) (div_nonneg (Nat.cast_nonneg _) hUnit.le)
  refine h.trans ((add_le_add hMean hRad).trans ?_)
  push_cast
  apply le_of_eq
  field_simp

set_option maxHeartbeats 1000000 in
theorem JointMoments.joint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : Ω → ℝ} (f : Frame) (N V R : ℕ) (dh : ℕ × Bands) (t : Bands)
    (hA : JointMoments μ A (angles N (vmax (lengthWord t)*f.weight) (estimates f V t)).1
      (angles N (vmax (lengthWord t)*f.weight) (estimates f V t)).2)
    (hB : JointMoments μ B (strips N R (vmax dh.1*f.weight) (estimates f V dh.2)).1
      (strips N R (vmax dh.1*f.weight) (estimates f V dh.2)).2) :
    expectation μ (fun x => A x*B x) ≤ (joint f N V R dh t:ℝ)/(unit:ℝ)^2 := by
  unfold Tri.Price.joint
  exact hA.product hB

end
end Tri.Price

end PartPriceJointMoments

section PartPriceCellIntegral

namespace Tri.Price

open MeasureTheory Filter Tri.Bary
open scoped ENNReal

noncomputable section

/-- The rectangle widths, layer-bin mass, and upper Jacobian factor in the integral. -/
def Box.paymentMass (b : Box) : ℝ :=
  (((b.k₁-b.k₀ : ℕ) * (b.p₁-b.p₀ : ℕ) * b.row.mass * b.mult : ℕ) : ℝ) /
    (100000000000000 * (b.subdiv : ℝ) * (b.delta : ℝ)^2)

theorem Box.paymentMass_nonneg (b : Box) : 0 ≤ b.paymentMass := by
  unfold Box.paymentMass
  positivity

theorem Box.multiply_ge (b : Box) (hsub : 0 < b.subdiv) (hdel : 0 < b.delta) (c : ℕ) :
    (whole : ℝ) * (b.paymentMass * ((c : ℝ)/(unit : ℝ)^2)) ≤ (b.multiply c : ℝ) := by
  let a := (b.k₁-b.k₀)*(b.p₁-b.p₀)*(b.row.mass*b.mult*c)
  let d := 100000000000000000000*b.subdiv*(b.delta*b.delta)
  have hd : 0 < d := by dsimp [d]; positivity
  have hj : (a : ℝ)/(d : ℝ) ≤ (b.multiply c : ℝ) := ceilRatio_ge hd
  refine le_trans ?_ hj
  apply le_of_eq
  have hs : (b.subdiv : ℝ) ≠ 0 := by exact_mod_cast hsub.ne'
  have ht : (b.delta : ℝ) ≠ 0 := by exact_mod_cast hdel.ne'
  unfold whole unit Box.paymentMass a d
  push_cast
  field_simp
  ring

/-- Turn a real probability average into an upward-rounded nonnegative box cost. -/
theorem Box.cellLIntegral_le_of_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (b : Box) (hsub : 0 < b.subdiv) (hdel : 0 < b.delta) (c : ℕ) {f : Ω → ℝ}
    (hfi : Integrable f μ) (hfn : 0 ≤ᵐ[μ] f)
    (hmean : expectation μ f ≤ (c : ℝ)/(unit : ℝ)^2) :
    (whole : ℝ≥0∞)*(∫⁻ x, ENNReal.ofReal (f x) ∂(ENNReal.ofReal b.paymentMass • μ)) ≤
      (b.multiply c : ℝ≥0∞) := by
  rw [lintegral_smul_measure, smul_eq_mul, ← ofReal_integral_eq_lintegral_ofReal hfi hfn]
  have h₁ : (0 : ℝ) ≤ whole := Nat.cast_nonneg _
  have h₂ := b.paymentMass_nonneg
  have hc := ENNReal.ofReal_le_ofReal (b.multiply_ge hsub hdel c)
  rw [ENNReal.ofReal_mul h₁, ENNReal.ofReal_mul h₂, ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast] at hc
  refine le_trans ?_ hc
  gcongr
  exact hmean

/-- Use domination of the weighted measure and of the physical integrand on a single bin. -/
theorem Box.cellLIntegral_mono_of_mean {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    (b : Box) (hsub : 0 < b.subdiv) (hdel : 0 < b.delta) (c : ℕ) {f : Ω → ℝ}
    (hfi : Integrable f μ) (hfn : 0 ≤ᵐ[μ] f)
    (hmean : expectation μ f ≤ (c : ℝ)/(unit : ℝ)^2) {g : Ω → ℝ≥0∞}
    (hν : ν ≤ ENNReal.ofReal b.paymentMass • μ)
    (hg : ∀ᵐ x ∂ν, g x ≤ ENNReal.ofReal (f x)) :
    (whole : ℝ≥0∞)*(∫⁻ x, g x ∂ν) ≤ (b.multiply c : ℝ≥0∞) := by
  refine le_trans ?_ (b.cellLIntegral_le_of_mean hsub hdel c hfi hfn hmean)
  gcongr 1
  exact (lintegral_mono_ae hg).trans (lintegral_mono' hν fun _ => le_rfl)

/-- The same charge applies after transporting the physical integrand to box coordinates. -/
theorem Box.cellLIntegral_map_of_mean {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Measure X} {T : X → Ω}
    (b : Box) (hsub : 0 < b.subdiv) (hdel : 0 < b.delta) (c : ℕ) {f : Ω → ℝ}
    (hfi : Integrable f μ) (hfn : 0 ≤ᵐ[μ] f)
    (hmean : expectation μ f ≤ (c : ℝ)/(unit : ℝ)^2) {g : X → ℝ≥0∞}
    (hT : AEMeasurable T ν) (hν : Measure.map T ν ≤ ENNReal.ofReal b.paymentMass • μ)
    (hg : ∀ᵐ x ∂ν, g x ≤ ENNReal.ofReal (f (T x))) :
    (whole : ℝ≥0∞)*(∫⁻ x, g x ∂ν) ≤ (b.multiply c : ℝ≥0∞) := by
  have hb := b.cellLIntegral_mono_of_mean hsub hdel c hfi hfn hmean hν
    (g := fun y => ENNReal.ofReal (f y)) (Eventually.of_forall fun _ => le_rfl)
  have hfm : AEMeasurable (fun y => ENNReal.ofReal (f y)) (Measure.map T ν) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable hfi.aestronglyMeasurable.aemeasurable).mono_ac
      (Measure.absolutelyContinuous_of_le_smul hν)
  rw [lintegral_map' hfm hT] at hb
  refine le_trans ?_ hb
  gcongr 1
  exact lintegral_mono_ae hg

theorem Box.cellLIntegral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (b : Box) (hsub : 0 < b.subdiv) (hdel : 0 < b.delta)
    (dh : ℕ × Bands) (t : Bands) {A B : Ω → ℝ}
    (hA : JointMoments μ A
      (angles b.full (vmax (lengthWord t)*(frame b).weight)
        (estimates (frame b) b.variance t)).1
      (angles b.full (vmax (lengthWord t)*(frame b).weight)
        (estimates (frame b) b.variance t)).2)
    (hB : JointMoments μ B
      (strips b.full b.rNumer (vmax dh.1*(frame b).weight)
        (estimates (frame b) b.variance dh.2)).1
      (strips b.full b.rNumer (vmax dh.1*(frame b).weight)
        (estimates (frame b) b.variance dh.2)).2) :
    (whole : ℝ≥0∞)*
      (∫⁻ x, ENNReal.ofReal (A x*B x) ∂(ENNReal.ofReal b.paymentMass • μ)) ≤
      (b.multiply (joint (frame b) b.full b.variance b.rNumer dh t) : ℝ≥0∞) := by
  refine b.cellLIntegral_le_of_mean hsub hdel _ (hA.memLp.integrable_mul hB.memLp) ?_
    (JointMoments.joint (frame b) b.full b.variance b.rNumer dh t hA hB)
  filter_upwards [hA.nonneg, hB.nonneg] with x hxA hxB
  exact mul_nonneg hxA hxB

end
end Tri.Price

end PartPriceCellIntegral

section PartOuterBaryMoments

namespace Tri.Bary

noncomputable section

theorem Grid.average_interp_sq_le {n : ℕ} (G : Grid n) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hG : G.VarianceBounds r) (f : Vertex n → ℝ) (c : ℝ) :
    G.average (fun x => (interpolate n f x-c)^2) ≤
      r*interpolate n (fun v => (f v-c)^2) G.mean+(1-r)*(interpolate n f G.mean-c)^2 := by
  induction G generalizing c with
  | empty =>
    change (f ()-c)^2 ≤ r*(f ()-c)^2+(1-r)*(f ()-c)^2
    exact le_of_eq (by ring)
  | @add n A G ih =>
    obtain ⟨hA,hG⟩ := hG
    let left := fun v : Vertex n => f (false,v)
    let right := fun v : Vertex n => f (true,v)
    let mid := fun v : Vertex n => blend A.mean (left v) (right v)
    let diff := fun v : Vertex n => right v-left v
    let L := fun x : Coordinate n => (interpolate n mid x-c)^2
    let R := fun x : Coordinate n => (interpolate n diff x)^2
    let L₀ := interpolate n (fun v => (mid v-c)^2) G.mean
    let R₀ := interpolate n (fun v => (diff v)^2) G.mean
    let P := (interpolate n mid G.mean-c)^2
    let α := A.mean*(1-A.mean)
    have hμ := A.mean_in_unit
    have hα : 0 ≤ α := mul_nonneg hμ.1 (sub_nonneg.mpr hμ.2)
    have hA' : A.variance ≤ r*α := by
      unfold α
      simpa only [Axis.VarianceBound,mul_assoc] using hA
    have hLeft : G.average L ≤ r*L₀+(1-r)*P := ih hG mid c
    have hRight₀ : G.average R ≤ r*R₀+(1-r)*(interpolate n diff G.mean)^2 := by
      simpa only [sub_zero,R,R₀] using (ih hG diff 0)
    have hJ : (interpolate n diff G.mean)^2 ≤ R₀ := by simpa only [sub_zero,R₀] using G.interpolate_sq_le diff 0
    have hRight : G.average R ≤ R₀ := by
      refine hRight₀.trans ?_
      have h := mul_le_mul_of_nonneg_left hJ (sub_nonneg.mpr hr₁)
      linarith only [h]
    have hR_nonneg : 0 ≤ G.average R := G.average_nonneg (fun _ _ => sq_nonneg _)
    have hac (x : Coordinate n) :
        A.average (fun t => (interpolate (n+1) f (t,x)-c)^2) = L x+A.variance*R x := by
      change A.average (fun t => (blend t (interpolate n left x) (interpolate n right x)-c)^2) = _
      rw [A.average_sq_blend]
      unfold L R mid diff
      rw [interpolate_blend,interpolate_sub]
    have hIdeal : interpolate (n+1) (fun v => (f v-c)^2) (Grid.add A G).mean = L₀+α*R₀ := by
      change blend A.mean (interpolate n (fun v => (left v-c)^2) G.mean)
        (interpolate n (fun v => (right v-c)^2) G.mean) = _
      rw [← interpolate_blend]
      have he : (fun v : Vertex n => blend A.mean ((left v-c)^2) ((right v-c)^2)) =
          fun v => (mid v-c)^2+α*(diff v)^2 := by
        funext v
        exact blend_sq _ _ _ _
      rw [he,interpolate_add,interpolate_mul]
    have hMid : (interpolate (n+1) f (Grid.add A G).mean-c)^2 = P := by
      change (blend A.mean (interpolate n left G.mean) (interpolate n right G.mean)-c)^2 = _
      unfold P mid
      rw [interpolate_blend]
    rw [hIdeal,hMid]
    calc
      _ = G.average (fun x => L x+A.variance*R x) := by
        rw [Grid.average]
        exact G.average_congr fun x _ => hac x
      _ = G.average L+A.variance*G.average R := by
        rw [G.average_add,G.average_mul]
      _ ≤ (r*L₀+(1-r)*P)+(r*α)*R₀ :=
        by exact add_le_add hLeft (mul_le_mul hA' hRight hR_nonneg (mul_nonneg hr₀ hα))
      _ = _ := by ring

theorem Grid.interp_variance_le {n : ℕ} (G : Grid n) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hG : G.VarianceBounds r) (f : Vertex n → ℝ) :
    G.average (fun x => (interpolate n f x-G.average (interpolate n f))^2) ≤
      r*interpolate n (fun v => (f v-G.average (interpolate n f))^2) G.mean := by
  rw [G.average_interpolate]
  simpa only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] using
    G.average_interp_sq_le hr₀ hr₁ hG f (interpolate n f G.mean)

end
end Tri.Bary

end PartOuterBaryMoments

section PartOuterBaryProduct

open Finset Real

namespace Tri.Bary

noncomputable section

theorem Grid.average_product_cauchy {n : ℕ} (G : Grid n) (f g : Coordinate n → ℝ) :
    G.average (fun x => f x*g x) ≤
      sqrt (G.average (fun x => (f x)^2))*sqrt (G.average (fun x => (g x)^2)) := by
  let F := fun x => sqrt (G.weight x)*f x
  let H := fun x => sqrt (G.weight x)*g x
  have he : (∑ x ∈ G.nodes, F x * H x) = G.average (fun x => f x*g x) := by
    rw [G.average_eq_sum]
    apply sum_congr rfl
    intro x hx
    unfold F H
    rw [show sqrt (G.weight x)*f x*(sqrt (G.weight x)*g x) =
      (sqrt (G.weight x))^2*(f x*g x) by ring, sq_sqrt (G.weight_nonneg x hx)]
  have hs (v : Coordinate n → ℝ) :
      (∑ x ∈ G.nodes, (sqrt (G.weight x)*v x)^2) = G.average (fun x => (v x)^2) := by
    rw [G.average_eq_sum]
    exact sum_congr rfl fun x hx => by rw [mul_pow,sq_sqrt (G.weight_nonneg x hx)]
  have h := Real.sum_mul_le_sqrt_mul_sqrt G.nodes F H
  change (∑ x ∈ G.nodes, F x*H x) ≤
    sqrt (∑ x ∈ G.nodes, (sqrt (G.weight x)*f x)^2)*
      sqrt (∑ x ∈ G.nodes, (sqrt (G.weight x)*g x)^2) at h
  rwa [he,hs,hs] at h

theorem Grid.average_sq_shift {n : ℕ} (G : Grid n) (f : Coordinate n → ℝ) (a : ℝ) :
    G.average (fun x => (f x-a)^2) = G.average (fun x => (f x-G.average f)^2)+(G.average f-a)^2 := by
  let m := G.average f
  let g := fun x => f x-m
  have hz : G.average g = 0 := by
    unfold g
    rw [G.average_sub f (fun _ => m),G.average_const]
    exact sub_self m
  have he : (fun x => (f x-a)^2) = fun x => (g x)^2+2*(m-a)*g x+(m-a)^2 := by
    funext x
    unfold g
    ring
  rw [he,G.average_add (fun x => (g x)^2+2*(m-a)*g x) (fun _ => (m-a)^2),
    G.average_add (fun x => (g x)^2) (fun x => 2*(m-a)*g x),G.average_mul,hz,mul_zero,add_zero,
    G.average_const]

theorem Grid.average_sq_min {n : ℕ} (G : Grid n) (f : Coordinate n → ℝ) (a : ℝ) :
    G.average (fun x => (f x-G.average f)^2) ≤ G.average (fun x => (f x-a)^2) := by
  rw [G.average_sq_shift f a]
  exact le_add_of_nonneg_right (sq_nonneg (G.average f-a))

theorem Grid.average_product_center {n : ℕ} (G : Grid n) (f g : Coordinate n → ℝ) :
    G.average (fun x => f x*g x) = G.average f*G.average g+
      G.average (fun x => (f x-G.average f)*(g x-G.average g)) := by
  let a := G.average f
  let b := G.average g
  let h := fun x => (f x-a)*(g x-b)
  have he : (fun x => f x*g x) = fun x => (h x+(b*f x+a*g x))-a*b := by
    funext x
    unfold h
    ring
  rw [he,G.average_sub (fun x => h x+(b*f x+a*g x)) (fun _ => a*b),
    G.average_add h (fun x => b*f x+a*g x),G.average_add (fun x => b*f x) (fun x => a*g x),
    G.average_mul,G.average_mul,G.average_const]
  change G.average h+(b*a+a*b)-a*b = a*b+G.average h
  ring

/-- A covariance bound with independently chosen centers for the two second moments. -/
theorem Grid.average_product_le {n : ℕ} (G : Grid n) (f g : Coordinate n → ℝ) (a b : ℝ) :
    G.average (fun x => f x*g x) ≤ G.average f*G.average g+
      sqrt (G.average (fun x => (f x-a)^2))*sqrt (G.average (fun x => (g x-b)^2)) := by
  rw [G.average_product_center]
  refine add_le_add le_rfl ((G.average_product_cauchy _ _).trans ?_)
  exact mul_le_mul (sqrt_le_sqrt (G.average_sq_min f a)) (sqrt_le_sqrt (G.average_sq_min g b))
    (sqrt_nonneg _) (sqrt_nonneg _)

theorem Grid.average_product_le_of_bounds {n : ℕ} (G : Grid n) (f g : Coordinate n → ℝ)
    {a b A B ma mb ra rb : ℝ}
    (hf : ∀ x ∈ G.nodes, 0 ≤ f x ∧ f x ≤ A) (hg : ∀ x ∈ G.nodes, 0 ≤ g x ∧ g x ≤ B)
    (hfa : G.average f ≤ ma) (hgb : G.average g ≤ mb)
    (hra : sqrt (G.average (fun x => (f x-a)^2)) ≤ ra)
    (hrb : sqrt (G.average (fun x => (g x-b)^2)) ≤ rb) :
    G.average (fun x => f x*g x) ≤ min (A*mb) (min (ma*B) (ma*mb+ra*rb)) := by
  have hf₀ : 0 ≤ G.average f := G.average_nonneg fun x hx => (hf x hx).1
  have hg₀ : 0 ≤ G.average g := G.average_nonneg fun x hx => (hg x hx).1
  have hA : 0 ≤ A := by
    rw [← G.average_const A]
    exact hf₀.trans (G.average_mono fun x hx => (hf x hx).2)
  have hB : 0 ≤ B := by
    rw [← G.average_const B]
    exact hg₀.trans (G.average_mono fun x hx => (hg x hx).2)
  have one : G.average (fun x => f x*g x) ≤ A*mb := by
    refine (G.average_mono (fun x hx => mul_le_mul_of_nonneg_right (hf x hx).2 (hg x hx).1)).trans ?_
    rw [G.average_mul]
    exact mul_le_mul_of_nonneg_left hgb hA
  have two : G.average (fun x => f x*g x) ≤ ma*B := by
    refine (G.average_mono (g := fun x => B*f x) (fun x hx => ?_)).trans ?_
    · rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (hg x hx).2 (hf x hx).1
    · rw [G.average_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_right hfa hB
  have three : G.average (fun x => f x*g x) ≤ ma*mb+ra*rb :=
    (G.average_product_le f g a b).trans (add_le_add (mul_le_mul hfa hgb hg₀ (hf₀.trans hfa))
      (mul_le_mul hra hrb (sqrt_nonneg _) ((sqrt_nonneg _).trans hra)))
  exact le_min one (le_min two three)

end
end Tri.Bary

end PartOuterBaryProduct

section PartOuterBaryLayer

open Finset

namespace Tri.LayerBox

open Tri.Bary

noncomputable section

def pointOfCoordinate (x : Bary.Coordinate 4) : Point :=
  ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1⟩

def vertexOfBits (x : Bary.Vertex 4) : Vertex :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2.1)

def layerGrid (K P U V : Bary.Axis) : Bary.Grid 4 :=
  .add K (.add P (.add U (.add V .empty)))

def layerMean (K P U V : Bary.Axis) : Point :=
  ⟨K.mean,P.mean,U.mean,V.mean⟩

theorem layerGrid_mean (K P U V : Bary.Axis) :
    pointOfCoordinate (layerGrid K P U V).mean = layerMean K P U V := rfl

theorem layerMean_unit (K P U V : Bary.Axis) : UnitPoint (layerMean K P U V) :=
  ⟨K.mean_in_unit,P.mean_in_unit,U.mean_in_unit,V.mean_in_unit⟩

theorem layerGrid_unit (K P U V : Bary.Axis) {x : Bary.Coordinate 4}
    (hx : x ∈ (layerGrid K P U V).nodes) : UnitPoint (pointOfCoordinate x) := by
  change x ∈ K.support ×ˢ (P.support ×ˢ (U.support ×ˢ (V.support ×ˢ ({()} : Finset Unit)))) at hx
  simp only [mem_product] at hx
  exact ⟨K.in_unit _ hx.1,P.in_unit _ hx.2.1,U.in_unit _ hx.2.2.1,V.in_unit _ hx.2.2.2.1⟩

theorem interpolate_eq_layer (f : Vertex → ℝ) (x : Bary.Coordinate 4) :
    Bary.interpolate 4 (fun i => f (vertexOfBits i)) x = interp f (pointOfCoordinate x) := by
  simp only [Bary.interpolate,Bary.blend,interp,Fintype.sum_prod_type,Fintype.sum_bool,
    basis,bit,ite_true,Bool.false_eq_true,ite_false,pointOfCoordinate,vertexOfBits,mul_add,mul_assoc]
  ring

theorem layerInterp_continuous (f : Vertex → ℝ) :
    Continuous (fun x : Bary.Coordinate 4 => interp f (pointOfCoordinate x)) := by
  have h := Bary.interpolate_continuous 4 (fun i => f (vertexOfBits i))
  change Continuous (fun x => Bary.interpolate 4 (fun i => f (vertexOfBits i)) x) at h
  simpa only [interpolate_eq_layer] using h

theorem layerGrid_average_interp (K P U V : Bary.Axis) (f : Vertex → ℝ) :
    (layerGrid K P U V).average (fun x => interp f (pointOfCoordinate x)) =
      interp f (layerMean K P U V) := by
  calc
    _ = (layerGrid K P U V).average (Bary.interpolate 4 (fun i => f (vertexOfBits i))) := by
      exact (layerGrid K P U V).average_congr fun x _ => (interpolate_eq_layer f x).symm
    _ = Bary.interpolate 4 (fun i => f (vertexOfBits i)) (layerGrid K P U V).mean :=
      (layerGrid K P U V).average_interpolate _
    _ = _ := interpolate_eq_layer f _

theorem layerGrid_interp_sq_le (K P U V : Bary.Axis) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hK : K.VarianceBound r) (hP : P.VarianceBound r) (hU : U.VarianceBound r) (hV : V.VarianceBound r)
    (f : Vertex → ℝ) (c : ℝ) :
    (layerGrid K P U V).average (fun x => (interp f (pointOfCoordinate x)-c)^2) ≤
      r*interp (fun i => (f i-c)^2) (layerMean K P U V)+
        (1-r)*(interp f (layerMean K P U V)-c)^2 := by
  have h := (layerGrid K P U V).average_interp_sq_le hr₀ hr₁
    ⟨hK,hP,hU,hV,trivial⟩ (fun i => f (vertexOfBits i)) c
  rw [interpolate_eq_layer (fun i => (f i-c)^2),interpolate_eq_layer f,layerGrid_mean] at h
  simp only [interpolate_eq_layer] at h
  exact h

theorem layerGrid_interp_var_le (K P U V : Bary.Axis) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hK : K.VarianceBound r) (hP : P.VarianceBound r) (hU : U.VarianceBound r) (hV : V.VarianceBound r)
    (f : Vertex → ℝ) :
    (layerGrid K P U V).average (fun x =>
      (interp f (pointOfCoordinate x)-interp f (layerMean K P U V))^2) ≤
      r*interp (fun i => (f i-interp f (layerMean K P U V))^2) (layerMean K P U V) := by
  simpa only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] using
    layerGrid_interp_sq_le K P U V hr₀ hr₁ hK hP hU hV f (interp f (layerMean K P U V))

theorem layerGrid_average_affine (K P U V : Bary.Axis) (lo hi : Point) {f : Point → ℝ}
    (hf : MultiAffine f) :
    (layerGrid K P U V).average (fun x => f (coord lo hi (pointOfCoordinate x))) =
      f (coord lo hi (layerMean K P U V)) := by
  simp_rw [hf lo hi]
  exact layerGrid_average_interp K P U V _

theorem layerGrid_affine_var_le (K P U V : Bary.Axis) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hK : K.VarianceBound r) (hP : P.VarianceBound r) (hU : U.VarianceBound r) (hV : V.VarianceBound r)
    (lo hi : Point) {f : Point → ℝ} (hf : MultiAffine f) :
    (layerGrid K P U V).average (fun x =>
      (f (coord lo hi (pointOfCoordinate x))-f (coord lo hi (layerMean K P U V)))^2) ≤
      r*interp (fun i => (f (corner lo hi i)-f (coord lo hi (layerMean K P U V)))^2) (layerMean K P U V) := by
  simp_rw [hf lo hi]
  exact layerGrid_interp_var_le K P U V hr₀ hr₁ hK hP hU hV _

def layerLaw (K P U V : Bary.AxisLaw) : Bary.LawGrid 4 :=
  .add K (.add P (.add U (.add V .empty)))

def layerLawMean (K P U V : Bary.AxisLaw) : Point := ⟨K.mean,P.mean,U.mean,V.mean⟩

theorem layerLaw_mean (K P U V : Bary.AxisLaw) :
    pointOfCoordinate (layerLaw K P U V).mean = layerLawMean K P U V := rfl

theorem layerLawMean_unit (K P U V : Bary.AxisLaw) : UnitPoint (layerLawMean K P U V) :=
  ⟨K.mean_in_unit,P.mean_in_unit,U.mean_in_unit,V.mean_in_unit⟩

theorem layerLaw_unit (K P U V : Bary.AxisLaw) :
    ∀ᵐ x ∂(layerLaw K P U V).measure, UnitPoint (pointOfCoordinate x) := by
  filter_upwards [(layerLaw K P U V).unit_ae] with x hx
  exact ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩

theorem layerLaw_average_interp (K P U V : Bary.AxisLaw) (f : Vertex → ℝ) :
    (layerLaw K P U V).average (fun x => interp f (pointOfCoordinate x)) =
      interp f (layerLawMean K P U V) := by
  calc
    _ = (layerLaw K P U V).average (Bary.interpolate 4 (fun i => f (vertexOfBits i))) := by
      unfold Bary.LawGrid.average
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => (interpolate_eq_layer f x).symm)
    _ = Bary.interpolate 4 (fun i => f (vertexOfBits i)) (layerLaw K P U V).mean :=
      (layerLaw K P U V).average_interpolate _
    _ = _ := interpolate_eq_layer f _

theorem layerLaw_interp_sq_le (K P U V : Bary.AxisLaw) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hK : K.VarianceBound r) (hP : P.VarianceBound r) (hU : U.VarianceBound r) (hV : V.VarianceBound r)
    (f : Vertex → ℝ) (c : ℝ) :
    (layerLaw K P U V).average (fun x => (interp f (pointOfCoordinate x)-c)^2) ≤
      r*interp (fun i => (f i-c)^2) (layerLawMean K P U V)+
        (1-r)*(interp f (layerLawMean K P U V)-c)^2 := by
  have h := (layerLaw K P U V).average_interp_sq_le hr₀ hr₁
    ⟨hK,hP,hU,hV,trivial⟩ (fun i => f (vertexOfBits i)) c
  rw [interpolate_eq_layer (fun i => (f i-c)^2),interpolate_eq_layer f,layerLaw_mean] at h
  simp only [interpolate_eq_layer] at h
  exact h

theorem layerLaw_interp_var_le (K P U V : Bary.AxisLaw) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hK : K.VarianceBound r) (hP : P.VarianceBound r) (hU : U.VarianceBound r) (hV : V.VarianceBound r)
    (f : Vertex → ℝ) :
    (layerLaw K P U V).average (fun x =>
      (interp f (pointOfCoordinate x)-interp f (layerLawMean K P U V))^2) ≤
      r*interp (fun i => (f i-interp f (layerLawMean K P U V))^2) (layerLawMean K P U V) := by
  simpa only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] using
    layerLaw_interp_sq_le K P U V hr₀ hr₁ hK hP hU hV f (interp f (layerLawMean K P U V))

theorem layerLaw_average_affine (K P U V : Bary.AxisLaw) (lo hi : Point) {f : Point → ℝ}
    (hf : MultiAffine f) :
    (layerLaw K P U V).average (fun x => f (coord lo hi (pointOfCoordinate x))) =
      f (coord lo hi (layerLawMean K P U V)) := by
  simp_rw [hf lo hi]
  exact layerLaw_average_interp K P U V _

theorem layerLaw_affine_var_le (K P U V : Bary.AxisLaw) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hK : K.VarianceBound r) (hP : P.VarianceBound r) (hU : U.VarianceBound r) (hV : V.VarianceBound r)
    (lo hi : Point) {f : Point → ℝ} (hf : MultiAffine f) :
    (layerLaw K P U V).average (fun x =>
      (f (coord lo hi (pointOfCoordinate x))-f (coord lo hi (layerLawMean K P U V)))^2) ≤
      r*interp (fun i => (f (corner lo hi i)-f (coord lo hi (layerLawMean K P U V)))^2) (layerLawMean K P U V) := by
  simp_rw [hf lo hi]
  exact layerLaw_interp_var_le K P U V hr₀ hr₁ hK hP hU hV _

structure VarianceBox where
  kLaw : Bary.AxisLaw
  pLaw : Bary.AxisLaw
  uLaw : Bary.AxisLaw
  vLaw : Bary.AxisLaw
  factor : ℝ
  factor_nonneg : 0 ≤ factor
  factor_le_one : factor ≤ 1
  k_bound : kLaw.VarianceBound factor
  p_bound : pLaw.VarianceBound factor
  u_bound : uLaw.VarianceBound factor
  v_bound : vLaw.VarianceBound factor

def VarianceBox.law (b : VarianceBox) : Bary.LawGrid 4 := layerLaw b.kLaw b.pLaw b.uLaw b.vLaw

def VarianceBox.center (b : VarianceBox) : Point := layerLawMean b.kLaw b.pLaw b.uLaw b.vLaw

abbrev EndpointCoordinate := Bary.Coordinate 4

def endpointFn (f : Vertex → ℝ) (x : EndpointCoordinate) : ℝ := interp f (pointOfCoordinate x)

def VarianceBox.endpointMean (b : VarianceBox) (f : Vertex → ℝ) : ℝ := interp f b.center

def VarianceBox.endpointVarianceUpper (b : VarianceBox) (f : Vertex → ℝ) : ℝ :=
  b.factor*interp (fun i => (f i-b.endpointMean f)^2) b.center

theorem endpointFn_continuous (f : Vertex → ℝ) : Continuous (endpointFn f) := layerInterp_continuous f

theorem VarianceBox.endpoint_memLp (b : VarianceBox) (f : Vertex → ℝ) :
    MeasureTheory.MemLp (endpointFn f) 2 b.law.measure :=
  b.law.memLp_two_of_continuousOn (endpointFn_continuous f).continuousOn

theorem VarianceBox.endpoint_mean (b : VarianceBox) (f : Vertex → ℝ) :
    b.law.average (endpointFn f) = b.endpointMean f :=
  layerLaw_average_interp b.kLaw b.pLaw b.uLaw b.vLaw f

theorem VarianceBox.endpoint_variance (b : VarianceBox) (f : Vertex → ℝ) :
    b.law.average (fun x => (endpointFn f x-b.endpointMean f)^2) ≤ b.endpointVarianceUpper f :=
  layerLaw_interp_var_le b.kLaw b.pLaw b.uLaw b.vLaw b.factor_nonneg b.factor_le_one
    b.k_bound b.p_bound b.u_bound b.v_bound f

theorem VarianceBox.endpoint_mean_in (b : VarianceBox) (f : Vertex → ℝ) {lo hi : ℝ}
    (h : ∀ i, f i ∈ Set.Icc lo hi) : b.endpointMean f ∈ Set.Icc lo hi := by
  have hu := layerLawMean_unit b.kLaw b.pLaw b.uLaw b.vLaw
  unfold VarianceBox.endpointMean
  constructor
  · rw [← interp_const lo b.center]
    exact interp_mono hu (fun i => (h i).1)
  · rw [← interp_const hi b.center]
    exact interp_mono hu (fun i => (h i).2)

theorem VarianceBox.endpoint_in_ae (b : VarianceBox) (f : Vertex → ℝ) {lo hi : ℝ}
    (h : ∀ i, f i ∈ Set.Icc lo hi) : ∀ᵐ x ∂b.law.measure, endpointFn f x ∈ Set.Icc lo hi := by
  filter_upwards [layerLaw_unit b.kLaw b.pLaw b.uLaw b.vLaw] with x hx
  unfold endpointFn
  constructor
  · rw [← interp_const lo (pointOfCoordinate x)]
    exact interp_mono hx (fun i => (h i).1)
  · rw [← interp_const hi (pointOfCoordinate x)]
    exact interp_mono hx (fun i => (h i).2)

end
end Tri.LayerBox

end PartOuterBaryLayer
