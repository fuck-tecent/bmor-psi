import Conjectures.Tfc.Tf042.Variation
import Conjectures.Tfc.Tf044.Prior45Low
import Conjectures.Tfc.Tf044.Prior45TransferForms

-- Adapted from Goldbach Proofs Tf045.Plane (Apache-2.0).
section Prior45Plane
-- Uniform version of Tf042.Variation.slope_expand (Goldbach Proofs, Apache-2.0).
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry Dot042
noncomputable section
namespace TF45
variable {N : ℕ} {m : ℝ} {f w g : Profile N}

private theorem slope_expand_all (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hf : Domain m f) (hw : Domain m w) :
    ∀ᶠ α in 𝓝[>] 0, ∀ t : ℝ, slopeQ α (perturb f w t) =
      slopeQ α f + 2*t*mixedSlope α f w + t^2*slopeQ α w := by
  have hp : 1 < 2/m := (one_lt_div hm).mpr hu
  have hs : ∀ᶠ α in 𝓝[>] (0:ℝ), α < alphaZeroWindow N (2/m) :=
    (gt_mem_nhds (alphaZeroWindow_pos hn hp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hs] with α ha hwin
  intro t
  have hpar := zeroParameters_isAdmissible hn hp le_rfl ha hwin.le
  rw [←show 2/(2/m) = m by field_simp] at hf hw
  let K := rieszKernel N α
  have hff := hf.pair_int hf ha hpar.alpha_lt_N hpar
  have hfg := hf.pair_int hw ha hpar.alpha_lt_N hpar
  have hgf := hw.pair_int hf ha hpar.alpha_lt_N hpar
  have hgg := hw.pair_int hw ha hpar.alpha_lt_N hpar
  have he : pairEnergy K (perturb f w t) (perturb f w t) =
      pairEnergy K f f + 2*t*pairEnergy K f w + t^2*pairEnergy K w w := by
    have hexp : pairIntegrand K (perturb f w t) (perturb f w t) =
        fun z => pairIntegrand K f f z + t * pairIntegrand K f w z +
          t * pairIntegrand K w f z + t ^ 2 * pairIntegrand K w w z := by
      funext z
      simp only [perturb,pairIntegrand, Pi.add_apply, P2Mass.amplitude]
      ring
    have hsum1 : Integrable (fun z => pairIntegrand K f f z + t * pairIntegrand K f w z)
        (pairs N) := hff.add (hfg.const_mul t)
    have hsum2 : Integrable (fun z => pairIntegrand K f f z + t * pairIntegrand K f w z +
        t * pairIntegrand K w f z) (pairs N) := hsum1.add (hgf.const_mul t)
    have heven (z) : K (-z) = K z := by
      simp only [K,rieszKernel_eq_norm_rpow (show α < N from hpar.alpha_lt_N),norm_neg]
    rw [pairEnergy_even_swap heven w f]
    unfold pairEnergy lebesgue
    rw [hexp,integral_add hsum2 (hgg.const_mul (t ^ 2)),integral_add hsum1 (hgf.const_mul t),
      integral_add hff (hfg.const_mul t),integral_const_mul,integral_const_mul,integral_const_mul]
    have hsym := pairEnergy_even_swap heven f w
    unfold pairEnergy lebesgue at hsym
    rw [hsym]
    ring
  unfold slopeQ mixedSlope rieszDensityEnergy dot
  unfold K at he
  rw [he,show massL2 (perturb f w t) = _ from massL2_add_amplitude_quadratic hf.l2 hw.l2 t]
  unfold lebesgue
  ring

private theorem slopeScale (a t : ℝ) (f : Profile N) :
    slopeQ a (fun x => t*f x) = t^2 * slopeQ a f := by
  have he : rieszDensityEnergy N a (P2Mass.amplitude t f) = t^2 * rieszDensityEnergy N a f := by
    unfold rieszDensityEnergy pairEnergy
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    unfold pairIntegrand P2Mass.amplitude
    ring
  change (rieszDensityEnergy N a (P2Mass.amplitude t f) - massL2 (P2Mass.amplitude t f)) / a = _
  rw [he,P2Mass.massL2_amplitude]
  unfold slopeQ
  ring

theorem slopePlane (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hf : Domain m f) (hg : Domain m g) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ u v : ℝ, slopeQ a (fun x => u*f x + v*g x) =
      u^2*slopeQ a f + 2*u*v*mixedSlope a f g + v^2*slopeQ a g := by
  filter_upwards [slope_expand_all hn hm hu hf hg] with a h
  intro u v
  by_cases hzero : u = 0
  · subst u
    simpa only [zero_mul,zero_add,mul_zero,zero_pow (by decide : 2 ≠ 0)] using
      slopeScale a v g
  have hfun : (fun x => u*f x + v*g x) = (fun x => u*perturb f g (v/u) x) := by
    funext x
    simp only [perturb, Pi.add_apply,P2Mass.amplitude]
    field_simp
  rw [hfun,slopeScale,h]
  field_simp

theorem planeLower (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : Domain m f) (hg : Domain m g) (he : mixed f g = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ u v : ℝ,
      u^2*criticalForm f + v^2*criticalForm g - ε*(u^2+v^2) ≤
        slopeQ a (fun x => u*f x + v*g x) := by
  have hm0 := zero_lt_one.trans hm
  have hmixed := mixed_limit hn hm0 hu hf hg
  rw [he] at hmixed
  have he2 := half_pos hε
  filter_upwards [slopePlane hn hm0 hu hf hg,
    (slope_tendsto hn hm0 hu hf).eventually (lt_mem_nhds (sub_lt_self _ he2)),
    (slope_tendsto hn hm0 hu hg).eventually (lt_mem_nhds (sub_lt_self _ he2)),
    hmixed.eventually (lt_mem_nhds (neg_lt_zero.mpr he2)),
    hmixed.eventually (gt_mem_nhds he2)] with a ha h1 h2 h3 h4
  intro u v
  rw [ha]
  have h5 := mul_nonneg (sq_nonneg (u+v)) (show 0 ≤ ε/2 + mixedSlope a f g by linarith)
  have h6 := mul_nonneg (sq_nonneg (u-v)) (show 0 ≤ ε/2 - mixedSlope a f g by linarith)
  linarith only [h5, h6, mul_le_mul_of_nonneg_left h1.le (sq_nonneg u),
    mul_le_mul_of_nonneg_left h2.le (sq_nonneg v)]
end TF45
end
end Prior45Plane

-- Adapted from Goldbach Proofs Tf045.TrialCost (Apache-2.0).
section Prior45TrialCost
noncomputable section
namespace TF45
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
variable {N : ℕ} {m C δ ε : ℝ} {f g W : Profile N}

private theorem trialCross (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (wf : Integrable (fun x => W x*f x^2) volume)
    (wg : Integrable (fun x => W x*g x^2) volume) :
    Integrable (fun x => W x*f x*g x) volume := by
  refine (wf.norm.add wg.norm).mono' ?_ ?_
  · have eq : (fun x => W x*f x*g x) = fun x => (W x*f x^2/f x)*g x := by
      funext x
      by_cases h : f x = 0
      · simp [h]
      field_simp
    rw [eq]
    exact ((wf.aemeasurable.div hf.aestronglyMeasurable.aemeasurable).mul
      hg.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_pow]
  rw [mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  nlinarith [sq_nonneg (|f x|-|g x|)]

private theorem trialLin {X : Type} [MeasurableSpace X] {μ : Measure X} {F G H : X → ℝ}
    (hF : Integrable F μ) (hG : Integrable G μ) (hH : Integrable H μ) (s t r : ℝ) :
    Integrable (fun x=>s*F x+t*G x+r*H x) μ ∧
    (∫ x,s*F x+t*G x+r*H x ∂μ) = s*(∫ x,F x ∂μ)+t*(∫ x,G x ∂μ)+r*(∫ x,H x ∂μ) := by
  have h1 := hF.const_mul s
  have h2 := hG.const_mul t
  have h3 := hH.const_mul r
  refine ⟨(h1.add h2).add h3,?_⟩
  rw [integral_add (f:=fun x=>s*F x+t*G x) (h1.add h2) h3, integral_add h1 h2,
    integral_const_mul,integral_const_mul,integral_const_mul]

theorem trialPoly (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (wf : Integrable (fun x => W x*f x^2) volume)
    (wg : Integrable (fun x => W x*g x^2) volume)
    (wc : (∫ x,W x*f x*g x)=0)
    (ef : (∫ x,W x*f x^2)=criticalForm f-2*δ)
    (eg : (∫ x,W x*g x^2)=criticalForm g) (u v : ℝ) :
    Integrable (fun x => W x*(u*f x+v*g x)^2) volume ∧
    (∫ x,W x*(u*f x+v*g x)^2)=u^2*(criticalForm f-2*δ)+v^2*criticalForm g := by
  have eq (x : Space N) : W x*(u*f x+v*g x)^2 =
      u^2*(W x*f x^2)+2*u*v*(W x*f x*g x)+v^2*(W x*g x^2) := by ring
  simp only [eq]
  have pr := trialLin wf (trialCross hf hg wf wg) wg (u^2) (2*u*v) (v^2)
  rw [wc,ef,eg,mul_zero,add_zero] at pr
  exact pr

theorem trialCost {V : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (ac : a*C ≤ 1/2)
    (hf : MemLp f 2 volume) (wf : Integrable (fun x => W x*f x^2) volume)
    (cv : Continuous V) (lb : ∀ r : ℝ, 0 ≤ r → -C ≤ V r)
    (ub : ∀ᵐ x ∂volume, V ‖x‖ ≤ W x+ε/4) :
    Integrable (fun x=>V ‖x‖*f x^2) volume ∧
    massL2 f/2 ≤ (∫ x,f x^2/(1/(1+a*V ‖x‖))) ∧
    (∫ x,f x^2/(1/(1+a*V ‖x‖))) ≤
      massL2 f + a*((∫ x,W x*f x^2)+ε/4*massL2 f) := by
  have h1 := hf.integrable_sq.const_mul (-C)
  have h2 : Integrable (fun x=> W x*f x^2+ε/4*f x^2) volume :=
    wf.add (hf.integrable_sq.const_mul (ε/4))
  have lo : ∀ᵐ x ∂volume, -C*f x^2 ≤ V ‖x‖*f x^2 := by
    filter_upwards with x
    exact mul_le_mul_of_nonneg_right (lb _ (norm_nonneg _)) (sq_nonneg _)
  have hi : ∀ᵐ x ∂volume, V ‖x‖*f x^2 ≤ W x*f x^2+ε/4*f x^2 := by
    filter_upwards [ub] with x hx
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have hv : Integrable (fun x=>V ‖x‖*f x^2) volume := by
    refine (h1.norm.add h2.norm).mono' ?_ ?_
    · exact ((cv.comp continuous_norm).aestronglyMeasurable.mul hf.integrable_sq.aestronglyMeasurable)
    filter_upwards [lo,hi] with x hx hy
    simp only [Pi.add_apply,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [neg_le_abs (-C*f x^2), abs_nonneg (W x*f x^2+ε/4*f x^2)],
      by linarith [le_abs_self (W x*f x^2+ε/4*f x^2),abs_nonneg (-C*f x^2)]⟩
  have hlo := integral_mono_ae h1 hv lo
  have hhi := integral_mono_ae hv h2 hi
  rw [integral_const_mul] at hlo
  rw [integral_add wf (hf.integrable_sq.const_mul (ε/4)),integral_const_mul] at hhi
  have eq : (∫ x,f x^2) = massL2 f := by simp only [massL2,lebesgue,sq_abs]
  rw [eq] at hlo hhi
  rw [(formIdentity (V:=V) hf hv a).2]
  refine ⟨hv,?_,add_le_add_right (mul_le_mul_of_nonneg_left hhi ha.le) _⟩
  have pos : 0 ≤ massL2 f := by rw [←eq]; exact integral_nonneg (fun _=>sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hlo ha.le,mul_le_mul_of_nonneg_right ac pos]
end TF45
end
end Prior45TrialCost

-- Adapted from Goldbach Proofs Tf045.Trial (Apache-2.0).
section Prior45Trial
noncomputable section
namespace TF45
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
variable {N : ℕ} {m C δ ε : ℝ} {f g W : Profile N} {V : ℕ → ℝ → ℝ} {α : ℕ → ℝ}

set_option maxHeartbeats 500000 in
theorem trial (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : Dot042.Domain m f) (hg : Dot042.Domain m g)
    (nf : massL2 f = 1) (ng : massL2 g = 1)
    (fg : (∫ x,f x*g x)=0) (he : Dot042.mixed f g = 0)
    (wf : Integrable (fun x => W x*f x^2) volume)
    (wg : Integrable (fun x => W x*g x^2) volume)
    (wc : (∫ x,W x*f x*g x)=0)
    (ef : (∫ x,W x*f x^2)=criticalForm f-2*δ)
    (eg : (∫ x,W x*g x^2)=criticalForm g)
    (cv : ∀ i, Continuous (V i)) (lb : ∀ i, ∀ r : ℝ, 0 ≤ r → -C ≤ V i r)
    (ub : ∀ᵐ x ∂volume, ∀ i, V i ‖x‖ ≤ W x+1/((i:ℝ)+1))
    (ta : Tendsto α atTop (𝓝[>] 0)) (ep : 0<ε) (de : ε<δ/8) :
    ∀ᶠ i in atTop, Integrable (fun x=>V i ‖x‖*f x^2) volume ∧
    Integrable (fun x=>V i ‖x‖*g x^2) volume ∧
    (∫ x,f x^2/(1/(1+α i*V i ‖x‖)))≤2 ∧
    (∀ u v:ℝ, let h := fun x=>u*f x+v*g x;
      (1-α i*ε)*(∫ x,h x^2/(1/(1+α i*V i ‖x‖))) ≤ pairEnergy (rieszKernel N (α i)) h h) ∧
    (1+α i*ε)*(∫ x,f x^2/(1/(1+α i*V i ‖x‖)))+α i*δ ≤ pairEnergy (rieszKernel N (α i)) f f := by
  have eqp : 0 < ε/4 := by positivity
  have tp := ta.mono_right nhdsWithin_le_nhds
  have tc := tp.mul_const C
  have td := tp.mul_const (criticalForm f-2*δ+ε/4)
  rw [zero_mul] at tc td
  have ti := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [ta.eventually self_mem_nhdsWithin,tc.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    td.eventually (gt_mem_nhds zero_lt_one),ti.eventually (gt_mem_nhds eqp),
    ta.eventually (planeLower hn hm hu hf hg he eqp),
    ta.eventually ((Dot042.slope_tendsto hn (zero_lt_one.trans hm) hu hf).eventually
      (lt_mem_nhds (sub_lt_self _ eqp)))] with i ha hc hd hi pl sf
  have ap : 0 < α i := ha
  have hbound : ∀ᵐ x ∂volume, V i ‖x‖ ≤ W x+ε/4 := by
    filter_upwards [ub] with x hx
    exact (hx i).trans (add_le_add_right hi.le _)
  obtain ⟨vf,_,c1⟩ := trialCost ap hc.le hf.l2 wf (cv i) (lb i) hbound
  have vg := (trialCost ap hc.le hg.l2 wg (cv i) (lb i) hbound).1
  rw [ef,nf,mul_one] at c1
  have fw := c1.trans (show 1 + α i*(criticalForm f-2*δ+ε/4) ≤ 2 by linarith only [hd])
  refine ⟨vf,vg,fw,?_,?_⟩
  · intro u v
    let h := fun x=>u*f x+v*g x
    have hh : MemLp h 2 volume := (hf.l2.const_mul u).add (hg.l2.const_mul v)
    have mh : massL2 h = u^2+v^2 := by
      unfold h
      rw [massPoly hf.l2 hg.l2 u v,nf,ng,fg]
      ring
    obtain ⟨wh,eh⟩ := trialPoly hf.l2 hg.l2 wf wg wc ef eg u v
    obtain ⟨_,cl,cu⟩ := trialCost (f:=h) ap hc.le hh wh (cv i) (lb i) hbound
    rw [mh] at cl cu
    rw [eh] at cu
    have hl := pl u v
    change _ ≤ (pairEnergy (rieszKernel N (α i)) h h - massL2 h) / α i at hl
    rw [mh,le_div_iff₀ ap] at hl
    change (1-α i*ε)*(∫ x,h x^2/(1/(1+α i*V i ‖x‖))) ≤ pairEnergy (rieszKernel N (α i)) h h
    linarith only [hl,cu,mul_le_mul_of_nonneg_left cl (mul_pos ap ep).le,
      mul_nonneg (mul_pos ap (by linarith : 0<δ)).le (sq_nonneg u)]
  change criticalForm f-ε/4 < (pairEnergy (rieszKernel N (α i)) f f - massL2 f) / α i at sf
  rw [nf,lt_div_iff₀ ap] at sf
  linarith only [sf,c1,mul_le_mul_of_nonneg_left fw (mul_pos ap ep).le,
    mul_lt_mul_of_pos_left de ap,mul_pos ap ep]
end TF45
end
end Prior45Trial
