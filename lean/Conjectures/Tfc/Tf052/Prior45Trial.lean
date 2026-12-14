import Conjectures.Tfc.Tf052.Prior45TrialCost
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
