import Conjectures.Tfc.Tf055.PackSEigen
import Conjectures.Tfc.Tf039.AlphaZeroCorrelation
import Conjectures.Tfc.Tf055.Prior45TrialCost

-- Conjectures.Tfc.Tf055.SWeight
section UnitConjecturesTfcTf055SWeight
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000
namespace TF55.S
variable {N : ℕ} {m γ c C : ℝ}

-- The choice of exponent is the same as in Tf014.NormWeight.
private lemma powerLp (hN : 1 ≤ N) (hg : 0 < γ) :
    ∃ t : ℝ, 1 < t ∧ MemLp (fun x : Space N => (1+‖x‖)^(-γ)) (ENNReal.ofReal t) volume := by
  let t := (N:ℝ)/γ+2
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have ht : 1 < t := by unfold t; linarith [div_pos hn hg]
  have htp := zero_lt_one.trans ht
  refine ⟨t,ht,?_⟩
  have hm : Continuous (fun x : Space N => (1+‖x‖)^(-γ)) :=
    (continuous_const.add continuous_norm).rpow_const (fun x => Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)).ne')
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr htp).ne' ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal htp.le]
  have hh : (Module.finrank ℝ (Space N) : ℝ) < γ * t := by
    rw [finrank_euclideanSpace_fin,mul_comm]
    exact (div_lt_iff₀ hg).mp (by unfold t; linarith)
  refine (integrable_one_add_norm hh).congr ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),← Real.rpow_mul (by positivity),
    neg_mul]

theorem wtEventually (hN : 1 ≤ N) (hg : 0 < γ) (hc : 0 < c)
    {V : ℕ → ℝ → ℝ}
    (hv : ∀ j, Continuous (V j) ∧ ∀ r : ℝ, 0 ≤ r → c*(1+r)^γ-C ≤ V j r)
    (α : ℕ → ℝ) (ha : ∀ j, 0 < α j) (ht : Tendsto α atTop (𝓝 0)) :
    ∀ᶠ j in atTop, N55.Wt N (α j) (fun r => 1/(1+α j*V j r)) := by
  obtain ⟨t,ht1,hi⟩ := powerLp hN hg
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have ht' : Tendsto (fun j => α j*C) atTop (𝓝 0) := by simpa using ht.mul_const C
  have ht'' : Tendsto (fun j => t*α j) atTop (𝓝 0) := by simpa using ht.const_mul t
  filter_upwards [ht'.eventually_lt_const one_pos,ht''.eventually_lt_const hn,
    ht.eventually_lt_const (lt_min two_pos hn)] with j hC hN' ha'
  obtain ⟨hcv,hl⟩ := hv j
  have le (r : ℝ) (hr : 0 ≤ r) : α j*c*(1+r)^γ ≤ 1+α j*V j r := by
    nlinarith [mul_le_mul_of_nonneg_left (hl r hr) (ha j).le]
  have pos (r : ℝ) (hr : 0 ≤ r) : 0 < 1+α j*V j r :=
    lt_of_lt_of_le (mul_pos (mul_pos (ha j) hc) (Real.rpow_pos_of_pos (by linarith) _)) (le r hr)
  have co : Continuous (fun r => 1+α j*V j r) := continuous_const.add (continuous_const.mul hcv)
  refine ⟨hN,ha j,ha',fun r hr => one_div_pos.mpr (pos r hr),?_,?_,
    t,ht1,(lt_div_iff₀ (ha j)).mpr hN',?_⟩
  · refine ⟨1/(α j*c),fun r hr => one_div_le_one_div_of_le (mul_pos (ha j) hc) ?_⟩
    exact (le_mul_of_one_le_right (mul_pos (ha j) hc).le
      (Real.one_le_rpow (le_add_of_nonneg_right hr) hg.le)).trans (le _ hr)
  · exact continuousOn_const.div co.continuousOn fun x hx => (pos x hx).ne'
  · apply hi.of_le_mul (c := 1/(α j*c))
    · exact (continuous_const.div (co.comp continuous_norm) fun x => (pos _ (norm_nonneg x)).ne').aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_of_nonneg (one_div_pos.mpr (pos _ (norm_nonneg x))).le,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),Real.rpow_neg (by positivity),
        one_div,one_div,← mul_inv]
      exact inv_anti₀ (mul_pos (mul_pos (ha j) hc)
        (Real.rpow_pos_of_pos (by positivity) _)) (le _ (norm_nonneg x))
end TF55.S
end
end UnitConjecturesTfcTf055SWeight

-- Conjectures.Tfc.Tf055.STrialAux
section UnitConjecturesTfcTf055STrialAux
-- Adapted from Tf045.Plane and Tf045.TrialCost for a nonzero mixed term.
noncomputable section
namespace TF55.S
open TF45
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
    (wc : (∫ x,W x*f x*g x)=Dot042.mixed f g)
    (ef : (∫ x,W x*f x^2)=criticalForm f-2*δ)
    (eg : (∫ x,W x*g x^2)=criticalForm g) (u v : ℝ) :
    Integrable (fun x => W x*(u*f x+v*g x)^2) volume ∧
    (∫ x,W x*(u*f x+v*g x)^2)=u^2*(criticalForm f-2*δ)+2*u*v*Dot042.mixed f g+v^2*criticalForm g := by
  have eq (x : Space N) : W x*(u*f x+v*g x)^2 =
      u^2*(W x*f x^2)+2*u*v*(W x*f x*g x)+v^2*(W x*g x^2) := by ring
  simp only [eq]
  have pr := trialLin wf (trialCross hf hg wf wg) wg (u^2) (2*u*v) (v^2)
  rw [wc,ef,eg] at pr
  exact pr

open Dot042 hiding Space
theorem planeLower (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : Domain m f) (hg : Domain m g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ u v : ℝ,
      u^2*criticalForm f + 2*u*v*mixed f g + v^2*criticalForm g - ε*(u^2+v^2) ≤
        slopeQ a (fun x => u*f x + v*g x) := by
  have hm0 := zero_lt_one.trans hm
  have hmixed := mixed_limit hn hm0 hu hf hg
  have he2 := half_pos hε
  filter_upwards [slopePlane hn hm0 hu hf hg,
    (slope_tendsto hn hm0 hu hf).eventually (lt_mem_nhds (sub_lt_self _ he2)),
    (slope_tendsto hn hm0 hu hg).eventually (lt_mem_nhds (sub_lt_self _ he2)),
    hmixed.eventually (lt_mem_nhds (sub_lt_self _ he2)),
    hmixed.eventually (gt_mem_nhds (lt_add_of_pos_right _ he2))] with a ha h1 h2 h3 h4
  intro u v
  rw [ha]
  have h5 := mul_nonneg (sq_nonneg (u+v)) (show 0 ≤ ε/2 + (mixedSlope a f g-mixed f g) by linarith)
  have h6 := mul_nonneg (sq_nonneg (u-v)) (show 0 ≤ ε/2 - (mixedSlope a f g-mixed f g) by linarith)
  linarith only [h5, h6, mul_le_mul_of_nonneg_left h1.le (sq_nonneg u),
    mul_le_mul_of_nonneg_left h2.le (sq_nonneg v)]

variable {P : Profile N} {ℓ : ℝ}

theorem intP (hf : MemLp f 2 volume) (pm : AEMeasurable P volume)
    (pb : ∀ᵐ x ∂volume, 0 ≤ P x ∧ P x ≤ 1) :
    Integrable (fun x => P x*f x^2) volume := by
  refine hf.integrable_sq.mono' (pm.aestronglyMeasurable.mul hf.integrable_sq.aestronglyMeasurable) ?_
  filter_upwards [pb] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg hx.1 (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) hx.2

theorem costP {V : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (ac : a*C ≤ 1/2)
    (hf : MemLp f 2 volume) (wf : Integrable (fun x => W x*f x^2) volume)
    (cv : Continuous V) (lb : ∀ r : ℝ, 0 ≤ r → -C ≤ V r)
    (ub : ∀ᵐ x ∂volume, V ‖x‖ ≤ W x+ℓ*P x+ε/4)
    (pm : AEMeasurable P volume) (pb : ∀ᵐ x ∂volume, 0 ≤ P x ∧ P x ≤ 1) :
    Integrable (fun x=>V ‖x‖*f x^2) volume ∧
    massL2 f/2 ≤ (∫ x,f x^2/(1/(1+a*V ‖x‖))) ∧
    (∫ x,f x^2/(1/(1+a*V ‖x‖))) ≤
      massL2 f + a*((∫ x,W x*f x^2)+ℓ*(∫ x,P x*f x^2)+ε/4*massL2 f) := by
  have ip := intP hf pm pb
  have iw : Integrable (fun x => (W x+ℓ*P x)*f x^2) volume := by
    simp only [add_mul,mul_assoc]
    exact wf.add (ip.const_mul ℓ)
  have h := trialCost ha ac hf iw cv lb ub
  have he : (∫ x,(W x+ℓ*P x)*f x^2) = (∫ x,W x*f x^2)+ℓ*(∫ x,P x*f x^2) := by
    simp only [add_mul,mul_assoc]
    rw [integral_add wf (ip.const_mul ℓ),integral_const_mul]
  rw [he] at h
  exact h

theorem costPlane (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (nf : massL2 f = 1)
    (pm : AEMeasurable P volume) (pb : ∀ᵐ x ∂volume, 0 ≤ P x ∧ P x ≤ 1)
    (lp : 0<ℓ) (pg : ℓ*(∫ x,P x*g x^2) ≤ ε/16) (u v : ℝ) :
    ℓ*(∫ x, P x*(u*f x+v*g x)^2) ≤ 2*u^2*ℓ + 2*v^2*(ε/16) := by
  have hh : MemLp (fun x => u*f x + v*g x) 2 volume := (hf.const_mul u).add (hg.const_mul v)
  have i1 := hf.integrable_sq.const_mul (2*u^2)
  have i2 := (intP hg pm pb).const_mul (2*v^2)
  have h : (∫ x,P x*(u*f x+v*g x)^2) ≤ ∫ x,2*u^2*f x^2+2*v^2*(P x*g x^2) := by
    apply integral_mono_ae (intP hh pm pb) (i1.add i2)
    filter_upwards [pb] with x hx
    simp only [Pi.add_apply]
    nlinarith only [mul_nonneg hx.1 (sq_nonneg (u*f x-v*g x)),
      mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg (u*f x))]
  have he : (∫ x,f x^2)=1 := by simpa only [massL2,lebesgue,sq_abs] using nf
  rw [integral_add i1 i2,integral_const_mul,integral_const_mul,he] at h
  linarith only [mul_le_mul_of_nonneg_left h lp.le,mul_le_mul_of_nonneg_left pg (sq_nonneg v)]
end TF55.S
end
end UnitConjecturesTfcTf055STrialAux

-- Conjectures.Tfc.Tf055.STrial
section UnitConjecturesTfcTf055STrial
-- Adapted from Tf045.Trial, with an additional nonnegative perturbation.
noncomputable section
namespace TF55.S
open TF45
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
variable {N : ℕ} {m C δ ε : ℝ} {ℓ : ℝ} {f g W P : Profile N} {V : ℕ → ℝ → ℝ} {α : ℕ → ℝ}

set_option maxHeartbeats 500000 in
theorem trial (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : Dot042.Domain m f) (hg : Dot042.Domain m g)
    (nf : massL2 f = 1) (ng : massL2 g = 1)
    (fg : (∫ x,f x*g x)=0)
    (wf : Integrable (fun x => W x*f x^2) volume)
    (wg : Integrable (fun x => W x*g x^2) volume)
    (wc : (∫ x,W x*f x*g x)=Dot042.mixed f g)
    (ef : (∫ x,W x*f x^2)=criticalForm f-2*δ)
    (eg : (∫ x,W x*g x^2)=criticalForm g)
    (cv : ∀ i, Continuous (V i)) (lb : ∀ i, ∀ r : ℝ, 0 ≤ r → -C ≤ V i r)
    (ub : ∀ᵐ x ∂volume, ∀ i, V i ‖x‖ ≤ W x+ℓ*P x+1/((i:ℝ)+1))
    (ta : Tendsto α atTop (𝓝[>] 0)) (ep : 0<ε) (de : ε<δ/8)
    (pm : AEMeasurable P volume) (pb : ∀ᵐ x ∂volume, 0 ≤ P x ∧ P x ≤ 1)
    (lp : 0<ℓ) (ld : ℓ<δ/8) (pg : ℓ*(∫ x,P x*g x^2) ≤ ε/16) :
    ∀ᶠ i in atTop, Integrable (fun x=>V i ‖x‖*f x^2) volume ∧
    Integrable (fun x=>V i ‖x‖*g x^2) volume ∧
    (∫ x,f x^2/(1/(1+α i*V i ‖x‖)))≤2 ∧
    (∀ u v:ℝ, let h := fun x=>u*f x+v*g x;
      (1-α i*ε)*(∫ x,h x^2/(1/(1+α i*V i ‖x‖))) ≤ pairEnergy (rieszKernel N (α i)) h h) ∧
    (1+α i*ε)*(∫ x,f x^2/(1/(1+α i*V i ‖x‖)))+α i*δ ≤ pairEnergy (rieszKernel N (α i)) f f := by
  have eqp : 0 < ε/4 := by positivity
  have tp := ta.mono_right nhdsWithin_le_nhds
  have tc := tp.mul_const C
  have td := tp.mul_const (criticalForm f-2*δ+ℓ+ε/4)
  rw [zero_mul] at tc td
  have ti := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [ta.eventually self_mem_nhdsWithin,tc.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    td.eventually (gt_mem_nhds zero_lt_one),ti.eventually (gt_mem_nhds eqp),
    ta.eventually (TF55.S.planeLower hn hm hu hf hg (show 0 < ε/8 by positivity)),
    ta.eventually ((Dot042.slope_tendsto hn (zero_lt_one.trans hm) hu hf).eventually
      (lt_mem_nhds (sub_lt_self _ eqp)))] with i ha hc hd hi pl sf
  have ap : 0 < α i := ha
  have hbound : ∀ᵐ x ∂volume, V i ‖x‖ ≤ W x+ℓ*P x+ε/4 := by
    filter_upwards [ub] with x hx
    exact (hx i).trans (add_le_add_right hi.le _)
  obtain ⟨vf,_,c1⟩ := costP ap hc.le hf.l2 wf (cv i) (lb i) hbound pm pb
  have vg := (costP ap hc.le hg.l2 wg (cv i) (lb i) hbound pm pb).1
  rw [ef,nf,mul_one] at c1
  have p1 : (∫ x,P x*f x^2) ≤ 1 := by
    have he : (∫ x,f x^2)=1 := by simpa only [massL2,lebesgue,sq_abs] using nf
    rw [←he]
    apply integral_mono_ae (intP hf.l2 pm pb) hf.l2.integrable_sq
    filter_upwards [pb] with x hx using mul_le_of_le_one_left (sq_nonneg _) hx.2
  have c1 := c1.trans (show _ ≤ 1 + α i*(criticalForm f-2*δ+ℓ+ε/4) by
    linarith only [mul_le_mul_of_nonneg_left p1 (mul_pos ap lp).le])
  have fw := c1.trans (show 1 + α i*(criticalForm f-2*δ+ℓ+ε/4) ≤ 2 by linarith only [hd])
  refine ⟨vf,vg,fw,?_,?_⟩
  · intro u v
    let h := fun x=>u*f x+v*g x
    have hh : MemLp h 2 volume := (hf.l2.const_mul u).add (hg.l2.const_mul v)
    have mh : massL2 h = u^2+v^2 := by
      unfold h
      rw [massPoly hf.l2 hg.l2 u v,nf,ng,fg]
      ring
    obtain ⟨wh,eh⟩ := TF55.S.trialPoly hf.l2 hg.l2 wf wg wc ef eg u v
    obtain ⟨_,cl,cu⟩ := costP (f:=h) ap hc.le hh wh (cv i) (lb i) hbound pm pb
    rw [mh] at cl cu
    rw [eh] at cu
    have hl := pl u v
    change _ ≤ (pairEnergy (rieszKernel N (α i)) h h - massL2 h) / α i at hl
    rw [mh,le_div_iff₀ ap] at hl
    change (1-α i*ε)*(∫ x,h x^2/(1/(1+α i*V i ‖x‖))) ≤ pairEnergy (rieszKernel N (α i)) h h
    have cp := costPlane hf.l2 hg.l2 nf pm pb lp pg u v
    have dd : 0 < δ-ℓ := by linarith
    linarith only [mul_le_mul_of_nonneg_left cp ap.le,hl,cu,mul_le_mul_of_nonneg_left cl (mul_pos ap ep).le,
      mul_nonneg (mul_pos ap dd).le (sq_nonneg u),mul_nonneg (mul_pos ap ep).le (sq_nonneg u)]
  change criticalForm f-ε/4 < (pairEnergy (rieszKernel N (α i)) f f - massL2 f) / α i at sf
  rw [nf,lt_div_iff₀ ap] at sf
  linarith only [sf,c1,mul_le_mul_of_nonneg_left fw (mul_pos ap ep).le,
    mul_lt_mul_of_pos_left de ap,mul_lt_mul_of_pos_left ld ap,mul_pos ap ep]
end TF55.S
end
end UnitConjecturesTfcTf055STrial
