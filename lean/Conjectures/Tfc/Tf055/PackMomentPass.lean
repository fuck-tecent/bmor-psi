import Conjectures.Tfc.Tf055.PackSApprox
import Conjectures.Tfc.Tf055.PackHessian

-- Conjectures.Tfc.Tf055.MomentEq
section UnitConjecturesTfcTf055MomentEq
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Tf051Proof Filter
open Dot042 (dot testPair)
namespace TF55
variable {N : ℕ} {p t t' s : ℝ} {f g z R1 R2 R3 : Profile N}

private theorem momentEntropy (hm : AEStronglyMeasurable f volume) (hf : Integrable (fun x => ent (f x)) volume)
    (h2 : Integrable (fun x => |f x|^2) volume) (mg : AEStronglyMeasurable g volume)
    (eg : ∀ᵐ x ∂volume, g x = f x*(1+z x)) (hz : ∀ᵐ x ∂volume, |z x| ≤ 1/2) :
    Integrable (fun x => ent (g x)) volume ∧
    Integrable (fun x => f x*Real.log (f x)*(g-f) x) volume := by
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (ent_cont.abs.continuousOn
    (s := Set.Icc (0:ℝ) 2))
  constructor
  · refine ((h2.const_mul B).add (hf.norm.const_mul 4)).mono'
      (ent_cont.comp_aestronglyMeasurable mg) ?_
    filter_upwards [eg,hz] with x ex zx
    obtain ⟨a,b⟩ := abs_le.mp zx
    have bv : |ent (1+z x)| ≤ B := hB (Set.mem_image_of_mem _ ⟨by linarith,by linarith⟩)
    simp only [Real.norm_eq_abs,Pi.add_apply,ex,entScale,sq_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm B,
      show (f x*(1+z x))^2*Real.log (f x) = (1+z x)^2*ent (f x) by unfold ent; ring,
      abs_mul ((1+z x)^2) (ent (f x)),abs_of_nonneg (sq_nonneg (1+z x))]
    exact add_le_add (mul_le_mul_of_nonneg_left bv (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _))
  refine hf.norm.mono' (((hm.aemeasurable.mul hm.aemeasurable.log).aestronglyMeasurable).mul
    (mg.sub hm)) ?_
  filter_upwards [eg,hz] with x ex zx
  rw [Pi.sub_apply,ex,show f x*Real.log (f x)*(f x*(1+z x)-f x)=ent (f x)*z x by
    unfold ent; ring,Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans (by simp)

private theorem intDiff {u v : Profile N} (a : Integrable u volume) (b : Integrable v volume) :
    Integrable (fun x => u x-v x) volume := a.sub b

set_option maxHeartbeats 650000 in
private theorem momentCore (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (mg : AEStronglyMeasurable g volume)
    (eg : ∀ᵐ x ∂volume, g x = f x*(1+z x)) (hz : ∀ᵐ x ∂volume, |z x| ≤ 1/2)
    (h1 : ∀ᵐ x ∂volume, R1 x = z x^2)
    (h2 : ∀ᵐ x ∂volume, R2 x = (1+z x)^(2/p)-1-(2/p)*z x)
    (h3 : ∀ᵐ x ∂volume, R3 x = (1+z x)^2*Real.log (1+z x)-z x) :
    (∫ x,f x^2*R1 x) = massL2 g-1-2*dot f (g-f) ∧
    (∫ x,f x^(2/p)*R2 x) = localLq (2/p) g-1-(2/p)*testPair (2/p) f (g-f) ∧
    (∫ x,f x^2*(R1 x*Real.log (f x)+R3 x)) =
      entropy g-entropy f-2*(∫ x,f x*Real.log (f x)*(g-f) x)-dot f (g-f) ∧
    Proper t g ∧ (∫ x,g x^(2/p)) = localLq (2/p) g := by
  have he := positive hn hp hu ht hf
  have hm : 0 < 2/p := div_pos two_pos (zero_lt_one.trans hp)
  have hb : ∀ᵐ x ∂volume, ‖g x‖ ≤ ‖2*f x‖ := by
    filter_upwards [eg,hz] with x ex zx
    rw [ex,norm_mul,norm_mul,mul_comm ‖(2:ℝ)‖]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (two_pos : (0:ℝ)<2)]
    obtain ⟨a,b⟩ := abs_le.mp zx
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have gl := (hf.l2.const_mul (2:ℝ)).mono mg hb
  have gm := (hf.lm.const_mul (2:ℝ)).mono mg hb
  have g2 : Integrable (fun x => |g x|^2) volume := gl.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have f2 : Integrable (fun x => |f x|^2) volume := hf.l2.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have gq : Integrable (absPow (2/p) g) volume := finite_power_integrable hm gm
  have fq : Integrable (absPow (2/p) f) volume := finite_power_integrable hm hf.lm
  have ef : Integrable (fun x => ent (f x)) volume := hf.proper ht.ne'
  obtain ⟨ei,el⟩ := momentEntropy hf.l2.aestronglyMeasurable ef f2 mg eg hz
  have idot : Integrable (fun x => f x*(g-f) x) volume := hf.l2.integrable_mul (gl.sub hf.l2)
  have itest : Integrable (fun x => f x^(2/p-1)*(g-f) x) volume := by
    refine fq.norm.mono' ((hf.l2.aemeasurable.pow_const _).mul
      (mg.sub hf.l2.aestronglyMeasurable).aemeasurable).aestronglyMeasurable ?_
    filter_upwards [he,eg,hz] with x hx ex zx
    rw [Pi.sub_apply,ex,show f x*(1+z x)-f x=f x*z x by ring,← mul_assoc,
      ← Real.rpow_add_one hx.ne',sub_add_cancel,absPow,abs_of_pos hx,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; linarith)
  have gp : ∀ᵐ x ∂volume,0 < g x := by
    filter_upwards [he,eg,hz] with x hx ex zx
    rw [ex]
    exact mul_pos hx (by linarith [(abs_le.mp zx).1])
  refine ⟨?_,?_,?_,fun _ => ei,?_⟩
  · rw [← hf.unit]
    unfold massL2 dot lebesgue
    rw [← integral_sub g2 f2,← integral_const_mul,← integral_sub (intDiff g2 f2) (idot.const_mul 2)]
    apply integral_congr_ae
    filter_upwards [eg,h1] with x ex ax
    simp only [sq_abs,Pi.sub_apply,ex,ax]
    ring
  · rw [← hf.mass]
    unfold localLq testPair lebesgue
    rw [← integral_sub gq fq,← integral_const_mul,← integral_sub (intDiff gq fq) (itest.const_mul _)]
    apply integral_congr_ae
    filter_upwards [eg,h2,he,gp,hz] with x ex ax hx gx zx
    simp only [Pi.sub_apply,absPow,abs_of_pos hx,abs_of_pos gx,ax]
    rw [ex, Real.mul_rpow hx.le (show 0 ≤ 1+z x by linarith [(abs_le.mp zx).1]),
      show f x*(1+z x)-f x=f x*z x by ring,← mul_assoc (f x^(2/p-1)) (f x),
      ← Real.rpow_add_one hx.ne',sub_add_cancel]
    ring
  · unfold entropy dot
    rw [← integral_sub ei ef,← integral_const_mul,
      ← integral_sub (intDiff ei ef) (el.const_mul 2),
      ← integral_sub (intDiff (intDiff ei ef) (el.const_mul 2)) idot]
    apply integral_congr_ae
    filter_upwards [eg,h1,h3] with x ex ax cx
    simp only [Pi.sub_apply,ex,ax,cx,entScale]
    unfold ent
    ring
  apply integral_congr_ae
  filter_upwards [gp] with x hx
  rw [absPow,abs_of_pos hx]

theorem momentEq (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hg : Champion p t' g)
    (eg : ∀ᵐ x ∂volume, g x = f x*(1+z x)) (hz : ∀ᵐ x ∂volume, |z x| ≤ 1/2)
    (h1 : ∀ᵐ x ∂volume, R1 x = z x^2)
    (h2 : ∀ᵐ x ∂volume, R2 x = (1+z x)^(2/p)-1-(2/p)*z x)
    (h3 : ∀ᵐ x ∂volume, R3 x = (1+z x)^2*Real.log (1+z x)-z x) :
    2*dot f (g-f) = -(∫ x,f x^2*R1 x) ∧
    (2/p)*testPair (2/p) f (g-f) = -(∫ x,f x^(2/p)*R2 x) ∧
    entropy g-entropy f = 2*(∫ x,f x*Real.log (f x)*(g-f) x)+dot f (g-f)+
      (∫ x,f x^2*(R1 x*Real.log (f x)+R3 x)) := by
  obtain ⟨a,b,c,_⟩ := momentCore hn hp hu ht hf hg.l2.aestronglyMeasurable eg hz h1 h2 h3
  rw [hg.unit] at a
  rw [hg.mass] at b
  exact ⟨by linarith only [a],by linarith only [b],by linarith only [c]⟩

theorem momentBack (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (mg : AEStronglyMeasurable g volume)
    (eg : ∀ᵐ x ∂volume, g x = f x*(1+z x)) (hz : ∀ᵐ x ∂volume, |z x| ≤ 1/2)
    (h1 : ∀ᵐ x ∂volume, R1 x = z x^2)
    (h2 : ∀ᵐ x ∂volume, R2 x = (1+z x)^(2/p)-1-(2/p)*z x)
    (h3 : ∀ᵐ x ∂volume, R3 x = (1+z x)^2*Real.log (1+z x)-z x)
    (e1 : 2*dot f (g-f) = -(∫ x,f x^2*R1 x))
    (e2 : (2/p)*testPair (2/p) f (g-f) = -(∫ x,f x^(2/p)*R2 x))
    (e3 : s = 2*(∫ x,f x*Real.log (f x)*(g-f) x)+dot f (g-f)+
      (∫ x,f x^2*(R1 x*Real.log (f x)+R3 x))) :
    massL2 g = 1 ∧ (∫ x,g x^(2/p)) = 1 ∧ entropy g = entropy f+s ∧ Proper t g := by
  obtain ⟨a,b,c,hg,d⟩ := momentCore hn hp hu ht hf mg eg hz h1 h2 h3
  exact ⟨by linarith only [a,e1],by linarith only [b,d,e2],by linarith only [c,e3],hg⟩

end TF55
end UnitConjecturesTfcTf055MomentEq

-- Conjectures.Tfc.Tf055.MomentPass
section UnitConjecturesTfcTf055MomentPass
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Tf051Proof Filter Topology
open Dot042 (dot testPair)
namespace TF55
variable {N : ℕ} {C : ℝ} {f : Profile N}

private theorem passWeighted {u : ℕ → Profile N} {v w b : Profile N}
    (h : ∀ᵐ x ∂volume, Tendsto (fun i => u i x) atTop (𝓝 (v x)))
    (m : ∀ i, AEStronglyMeasurable (u i) volume)
    (hb : ∀ i, ∀ᵐ x ∂volume, |u i x| ≤ b x)
    (mw : AEStronglyMeasurable w volume) (hi : Integrable (fun x => w x*b x) volume) :
    Tendsto (fun i => ∫ x,w x*u i x) atTop (𝓝 (∫ x,w x*v x)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun i => mw.mul (m i)) hi.abs ?_ ?_
  · intro i
    filter_upwards [hb i] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hx.trans (le_abs_self _)) (abs_nonneg _)
  filter_upwards [h] with x hx
  exact hx.const_mul _

set_option maxHeartbeats 600000 in
theorem momentPass {p t s : ℝ} {g R1 R2 R3 : Profile N} {d r1 r2 r3 : ℕ → Profile N}
    {a : ℕ → ℝ} (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t) (hf : Champion p t f)
    (hd : ∀ᵐ x ∂volume, Tendsto (fun i => d i x) atTop (𝓝 ((g-f) x)))
    (h1 : ∀ᵐ x ∂volume, Tendsto (fun i => r1 i x) atTop (𝓝 (R1 x)))
    (h2 : ∀ᵐ x ∂volume, Tendsto (fun i => r2 i x) atTop (𝓝 (R2 x)))
    (h3 : ∀ᵐ x ∂volume, Tendsto (fun i => r3 i x) atTop (𝓝 (R3 x)))
    (md : ∀ i, AEStronglyMeasurable (d i) volume)
    (m1 : ∀ i, AEStronglyMeasurable (r1 i) volume)
    (m2 : ∀ i, AEStronglyMeasurable (r2 i) volume)
    (m3 : ∀ i, AEStronglyMeasurable (r3 i) volume)
    (bd : ∀ i, ∀ᵐ x ∂volume, |d i x| ≤ 2*f x)
    (b1 : ∀ i, ∀ᵐ x ∂volume, |r1 i x| ≤ C)
    (b2 : ∀ i, ∀ᵐ x ∂volume, |r2 i x| ≤ C)
    (b3 : ∀ i, ∀ᵐ x ∂volume, |r3 i x| ≤ C)
    (hs : Tendsto a atTop (𝓝 s))
    (e1 : ∀ i, 2*dot f (d i) = -(∫ x,f x^2*r1 i x))
    (e2 : ∀ i, (2/p)*testPair (2/p) f (d i) = -(∫ x,f x^(2/p)*r2 i x))
    (e3 : ∀ i, a i = 2*(∫ x,f x*Real.log (f x)*(d i) x)+dot f (d i)+
      (∫ x,f x^2*(r1 i x*Real.log (f x)+r3 i x))) :
    2*dot f (g-f) = -(∫ x,f x^2*R1 x) ∧
    (2/p)*testPair (2/p) f (g-f) = -(∫ x,f x^(2/p)*R2 x) ∧
    s = 2*(∫ x,f x*Real.log (f x)*(g-f) x)+dot f (g-f)+
      (∫ x,f x^2*(R1 x*Real.log (f x)+R3 x)) := by
  have pos := positive hn hp hu ht hf
  have fm : AEStronglyMeasurable f volume := hf.l2.aestronglyMeasurable
  have f2 : Integrable (fun x => f x^2) volume := by
    simpa only [sq] using! (hf.l2.integrable_mul hf.l2 :
      Integrable (fun x => f x*f x) volume)
  have fq : Integrable (fun x => f x^(2/p)) volume := by
    apply (finite_power_integrable (div_pos two_pos (zero_lt_one.trans hp)) hf.lm).congr
    filter_upwards [pos] with x hx
    rw [absPow,abs_of_pos hx]
  have fe : Integrable (fun x => ent (f x)) volume := hf.proper ht.ne'
  have fl := fm.aemeasurable.log.aestronglyMeasurable
  have td := passWeighted hd md bd fm (by
    apply (f2.const_mul 2).congr
    filter_upwards with x
    ring)
  have tq := passWeighted hd md bd
    (fm.aemeasurable.pow_const (2/p-1)).aestronglyMeasurable (by
      apply (fq.const_mul 2).congr
      filter_upwards [pos] with x hx
      rw [mul_left_comm,← Real.rpow_add_one hx.ne',sub_add_cancel])
  have tl := passWeighted hd md bd (fm.mul fl) (by
    apply (fe.const_mul 2).congr
    filter_upwards with x
    simp only [ent,Pi.mul_apply]
    ring)
  have t1 := passWeighted h1 m1 (b := fun _ => C) b1 f2.aestronglyMeasurable (f2.mul_const C)
  have t2 := passWeighted h2 m2 (b := fun _ => C) b2 fq.aestronglyMeasurable (fq.mul_const C)
  have t3 : Tendsto (fun i => ∫ x,f x^2*(r1 i x*Real.log (f x)+r3 i x))
      atTop (𝓝 (∫ x,f x^2*(R1 x*Real.log (f x)+R3 x))) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun i => f2.aestronglyMeasurable.mul (((m1 i).mul fl).add (m3 i)))
      ((fe.abs.add f2).const_mul C) ?_ ?_
    · intro i
      filter_upwards [b1 i,b3 i] with x hx hy
      simp only [Real.norm_eq_abs,Pi.add_apply,ent,abs_mul,abs_of_nonneg (sq_nonneg (f x))]
      refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)).trans ?_
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right hx (abs_nonneg _)) hy) (sq_nonneg _)).trans_eq ?_
      ring
    filter_upwards [h1,h3] with x hx hy
    exact ((hx.mul_const _).add hy).const_mul _
  unfold dot testPair at *
  exact ⟨tendsto_nhds_unique ((td.const_mul 2).congr e1) t1.neg,
    tendsto_nhds_unique ((tq.const_mul (2/p)).congr e2) t2.neg,
    tendsto_nhds_unique (hs.congr e3) (((tl.const_mul 2).add td).add t3)⟩

end TF55
end UnitConjecturesTfcTf055MomentPass
