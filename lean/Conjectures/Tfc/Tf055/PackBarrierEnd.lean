import Conjectures.Tfc.Tf055.PackTwoSided
import Conjectures.Tfc.Tf055.PackNullPeak
import Conjectures.Tfc.Tf055.PackKernel

-- Conjectures.Tfc.Tf055.BarrierPoint
section UnitConjecturesTfcTf055BarrierPoint
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Dot042 (Domain dot)
namespace TF55
variable {N : ℕ} {m q a b C δ : ℝ} {f g h R : Profile N}

private theorem tail_gt {z u v : ℝ} (ha : 0<a) (_hb : 0<b) (hc : 0<C) (hd : 0<δ)
    (hu : 0<u) (hv : 0<v) (hz : δ*v < z)
    (ht : 2*(b+C)/a ≤ u/v) :
    0 < a*(u/v*z)-b*z-a*δ/2*u-C*δ*v := by
  have zp : 0 < z := (mul_pos hd hv).trans hz
  have lo := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp ht) zp.le
  have hi : δ*u < u/v*z := by
    have h := mul_lt_mul_of_pos_left hz (div_pos hu hv)
    rwa [show u/v*(δ*v) = δ*u by field_simp] at h
  linarith only [lo,mul_lt_mul_of_pos_left hi ha,mul_lt_mul_of_pos_left hz hc]

def gap (a b C δ q : ℝ) (h g : Profile N) (x : Space N) :=
  a*(wt N x/wt q x*h x*g x) - b*(h x*g x) -
  a*δ/2*(wt N x*g x) - C*δ*(wt q x*g x)

theorem gapPoint (hq : (N:ℝ)<q) (ha : 0<a) (hb : 0<b) (hc : 0<C) (hd : 0<δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (h g : Profile N) (x : Space N), h x ≤ η →
      g x = max 0 (h x-δ*wt q x) →
      0 ≤ gap a b C δ q h g x ∧ (gap a b C δ q h g x = 0 → h x ≤ δ*wt q x) := by
  have hqp : 0<q := (Nat.cast_nonneg N).trans_lt hq
  obtain ⟨r,hr⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (sub_pos.mpr hq)).eventually
    (eventually_ge_atTop (2*(b+C)/a)))
  let R := max r 1
  have rp : 0<R := lt_max_of_lt_right zero_lt_one
  refine ⟨δ * R^(-q),by positivity,?_⟩
  intro h g x hx hg
  by_cases hs : h x ≤ δ*wt q x
  · rw [max_eq_left (sub_nonpos.mpr hs)] at hg
    exact ⟨by simp [gap,hg],fun _ => hs⟩
  have hrx : R ≤ 1+‖x‖ := by
    by_contra! hl
    exact hs (hx.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) hl.le (neg_nonpos.mpr hqp.le)) hd.le))
  have ht : 2*(b+C)/a ≤ wt N x / wt q x := by
    unfold wt
    rw [←Real.rpow_sub (by positivity : 0 < 1+‖x‖),show -(N:ℝ)- -q=q-N by ring]
    exact hr _ ((le_max_left _ _).trans hrx)
  have gp : 0 < g x := hg.symm ▸ lt_max_of_lt_right (sub_pos.mpr (lt_of_not_ge hs))
  have hp := mul_pos (tail_gt ha hb hc hd (wt_pos _ _) (wt_pos _ _) (lt_of_not_ge hs) ht) gp
  have hh : 0 < gap a b C δ q h g x := by unfold gap; linarith only [hp]
  exact ⟨hh.le,fun h0 => (hh.ne' h0).elim⟩

end TF55
end
end UnitConjecturesTfcTf055BarrierPoint

-- Conjectures.Tfc.Tf055.SubIntegral
section UnitConjecturesTfcTf055SubIntegral
open MeasureTheory TfcTf000
namespace TF55
variable {N : ℕ}

theorem testInt {q : ℝ} (hq : (N:ℝ) < q) {h g : Profile N}
    (hh : MemLp h 2 volume) (hg : MemLp g 2 volume)
    (hb : ∀ᵐ x ∂volume, |h x| ≤ wt q x)
    (hu : ∀ᵐ x ∂volume, 0 ≤ g x ∧ g x ≤ wt q x) :
    Integrable g volume ∧ Integrable (fun x => wt N x*g x) volume ∧
    Integrable (fun x => wt q x*g x) volume ∧
    Integrable (fun x => wt N x/wt q x*h x*g x) volume := by
  have hi : Integrable g volume := by
    apply (wtInt hq).mono' hg.aestronglyMeasurable
    filter_upwards [hu] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have hm (r : ℝ) : Measurable (wt r (N:=N)) :=
    (measurable_const.add measurable_norm).pow_const _
  have hi' (r : ℝ) (hr : 0 ≤ r) : Integrable (fun x => wt r x*g x) volume := by
    apply hi.mono' ((hm r).aemeasurable.mul hg.aemeasurable).aestronglyMeasurable
    filter_upwards [hu] with x hx
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_of_nonneg (mul_nonneg (wt_pos r x).le hx.1)]
    exact mul_le_of_le_one_left hx.1 (wt_le hr x)
  have hw := hi' N (Nat.cast_nonneg N)
  refine ⟨hi,hw,hi' q ((Nat.cast_nonneg N).trans hq.le),?_⟩
  apply hw.mono' ((((hm N).div (hm q)).aemeasurable.mul hh.aemeasurable).mul
    hg.aemeasurable).aestronglyMeasurable
  filter_upwards [hb,hu] with x hx hy
  have hp := div_pos (wt_pos N x) (wt_pos q x)
  rw [Real.norm_eq_abs,Pi.mul_apply,Pi.mul_apply,Pi.div_apply,abs_mul,abs_mul,abs_of_pos hp,abs_of_nonneg hy.1]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hx hp.le).trans_eq
    (div_mul_cancel₀ _ (wt_pos q x).ne')) hy.1

end TF55
end UnitConjecturesTfcTf055SubIntegral

-- Conjectures.Tfc.Tf055.NearSmall
section UnitConjecturesTfcTf055NearSmall
open TfcTf000 TfcTf000.AlphaZero MeasureTheory Set Filter
namespace TF55

variable {N : ℕ} {m δ A : ℝ} {h g W : Profile N}

-- The positive part is monotone. The remaining weight difference can be
-- controlled against each endpoint of the positive part separately.
private theorem smallPoint {a b x y K : ℝ} (hd : 0 < δ)
    (hx : |x-y| ≤ K*x) (hy : |x-y| ≤ K*y) :
    let u := max 0 (a-δ*x)
    let v := max 0 (b-δ*y);
    -(K*δ)*(x*u+y*v) ≤ (a-b)*(u-v) := by
  intro u v
  have hu : 0 ≤ u := le_max_left _ _
  have hv : 0 ≤ v := le_max_left _ _
  have hm : 0 ≤ ((a-δ*x)-(b-δ*y))*(u-v) := by
    rcases le_total (a-δ*x) (b-δ*y) with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (max_le_max le_rfl h))
    exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (max_le_max le_rfl h))
  have h1 := mul_le_mul_of_nonneg_right (abs_le.mp hx).1 (mul_nonneg hd.le hu)
  have h2 := mul_le_mul_of_nonneg_right (abs_le.mp hy).2 (mul_nonneg hd.le hv)
  linarith only [hm,h1,h2]

private theorem smallLocal (hh : Dot042.Domain m h) (hg : Dot042.Domain m g)
    (hw : MemLp W 2 volume) (hd : 0 < δ)
    (eg : ∀ x, g x = max 0 (h x-δ*W x))
    (hA : ∀ x z : Space N, ‖z‖ ≤ 1 → |W (x-z)-W x| ≤ A*‖z‖*W x)
    {z : Space N} (hz : ‖z‖ ≤ 1) :
    -(A*‖z‖*δ)*(2*∫ x, W x*g x) ≤ ∫ x, (h (x+z)-h x)*(g (x+z)-g x) := by
  have hi : Integrable (fun x => W x*g x) volume := hw.integrable_mul hg.l2
  have hj : Integrable (fun x => W (x+z)*g (x+z)) volume := hi.comp_add_right z
  have mem (f : Profile N) (hf : MemLp f 2 volume) :
      MemLp (fun x => f (x+z)-f x) 2 volume :=
    (hf.comp_measurePreserving (measurePreserving_add_right volume z)).sub hf
  have hb : Integrable (fun x => (h (x+z)-h x)*(g (x+z)-g x)) volume :=
    (mem h hh.l2).integrable_mul (mem g hg.l2)
  have he : (∫ x, W (x+z)*g (x+z)+W x*g x) = 2*∫ x, W x*g x := by
    rw [integral_add hj hi,integral_add_right_eq_self (fun x => W x*g x) z,two_mul]
  rw [← he,← integral_const_mul]
  apply integral_mono ((hj.add hi).const_mul _) hb
  intro x
  simp only [Pi.add_apply,eg]
  apply smallPoint hd
  · have hh' := hA (x+z) z hz
    rw [add_sub_cancel_right,abs_sub_comm] at hh'
    exact hh'
  · simpa only [sub_neg_eq_add,norm_neg] using hA x (-z) (by simpa using hz)

private theorem smallNear (hn : 2 ≤ N) (hw : MemLp W 2 volume)
    (hA : ∀ x z : Space N, ‖z‖ ≤ 1 → |W (x-z)-W x| ≤ A*‖z‖*W x) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℝ} (h : Profile N), Dot042.Domain m h → ∀ δ : ℝ, 0 < δ →
      let g := fun x => max 0 (h x-δ*W x)
      Dot042.Domain m g → (∀ᵐ x ∂volume, g x ≤ W x) →
      -C*δ*(∫ x, W x*g x) ≤ ∫ z, nearPair h g z := by
  let _ : NeZero N := ⟨by omega⟩
  let K := criticalNearKernel N 1
  have hk : Integrable K volume :=
    criticalNearKernel_integrable (by omega) one_pos (by exact_mod_cast (by omega : 1 < N))
  refine ⟨|2*A*∫ z, K z|+1,by positivity,?_⟩
  intro m h hh d hd g hg hgw
  let I := ∫ x, W x*g x
  have hi : 0 ≤ I := by
    apply integral_nonneg_of_ae
    filter_upwards [hgw] with x hx
    have hp : 0 ≤ g x := le_max_left _ _
    exact mul_nonneg (hp.trans hx) hp
  have le : -(|2*A*∫ z, K z|+1)*d*I ≤ ∫ z, K z * (-(A*d)*(2*I)) := by
    rw [integral_mul_const]
    have hle := mul_le_mul_of_nonneg_right
      ((le_abs_self (2*A*∫ z, K z)).trans (le_add_of_nonneg_right zero_le_one))
      (mul_nonneg hd.le hi)
    linarith only [hle]
  apply le.trans
  apply integral_mono_ae (hk.mul_const _) (nearPair_int hh hg)
  filter_upwards [volume.ae_ne (0:Space N)] with z hz
  by_cases hb : z ∈ Metric.ball (0 : Space N) 1
  · have hz' : ‖z‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hb
    have hloc := smallLocal hh hg hw hd (fun _ => rfl) hA hz'.le
    unfold nearPair K criticalNearKernel
    rw [indicator_of_mem hb,indicator_of_mem hb]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hloc
      (Real.rpow_nonneg (norm_nonneg z) (0-(N:ℝ))))
    rw [show 1-(N:ℝ)=0-(N:ℝ)+1 by ring, Real.rpow_add_one (norm_pos_iff.mpr hz).ne']
    unfold I
    ring
  · simp only [nearPair,K,criticalNearKernel,indicator_of_notMem hb,zero_mul,le_refl]

theorem nearSmall (hn : 2 ≤ N) {q : ℝ} (hq : (N:ℝ) < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℝ} (h : Profile N), Dot042.Domain m h → ∀ δ : ℝ, 0 < δ →
      let W := fun x : Space N => (1+‖x‖)^(-q)
      let g := fun x => max 0 (h x-δ*W x)
      Dot042.Domain m g → (∀ᵐ x ∂volume, g x ≤ W x) →
      -C*δ*(∫ x, W x*g x) ≤ ∫ z, nearPair h g z := by
  have hq0 := lt_of_le_of_lt (Nat.cast_nonneg _) hq
  exact smallNear hn (weightDomain hn (by norm_num : (1:ℝ)<2) hq).l2 (weightDiff hq0)

end TF55
end UnitConjecturesTfcTf055NearSmall

-- Conjectures.Tfc.Tf055.BarrierEnd
section UnitConjecturesTfcTf055BarrierEnd
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Dot042 (Domain dot)
namespace TF55
variable {N : ℕ} {m q a b C δ : ℝ} {f g h R : Profile N}

private theorem gap_zero (hq : (N:ℝ)<q) (hh : Domain m h) (hg : Domain m g)
    (hu : ∀ᵐ x ∂volume, |h x| ≤ wt q x)
    (hv : ∀ᵐ x ∂volume, 0 ≤ g x ∧ g x ≤ wt q x ∧ (0 < g x → 0 ≤ h x))
    (he : SubEq m q a b (a*δ/2) h)
    (hn : -C*δ*(∫ x, wt q x*g x) ≤ ∫ z, nearPair h g z)
    (hp : ∀ᵐ x ∂volume, 0 ≤ gap a b C δ q h g x) :
    ∀ᵐ x ∂volume, gap a b C δ q h g x = 0 := by
  obtain ⟨_,i,j,k⟩ := testInt hq hh.l2 hg.l2 hu (hv.mono fun _ hx => ⟨hx.1,hx.2.1⟩)
  have l : Integrable (fun x => h x*g x) volume := hh.l2.integrable_mul hg.l2
  have u : Integrable (fun x => a*(wt N x/wt q x*h x*g x)-b*(h x*g x)) volume := (k.const_mul a).sub (l.const_mul b)
  have v : Integrable (fun x => a*(wt N x/wt q x*h x*g x)-b*(h x*g x)-a*δ/2*(wt N x*g x)) volume := u.sub (i.const_mul (a*δ/2))
  have hi : Integrable (gap a b C δ q h g) volume := v.sub (j.const_mul (C*δ))
  apply (integral_eq_zero_iff_of_nonneg_ae hp hi).mp
  apply le_antisymm _ (integral_nonneg_of_ae hp)
  unfold gap
  rw [integral_sub v (j.const_mul _),integral_sub u (i.const_mul _),
    integral_sub (k.const_mul _) (l.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const_mul]
  have he' := he g hg hv
  unfold dot at he'
  linarith only [he',hn]

theorem barrierEnd (hn : 2 ≤ N) (hm : 1 < m) (hq : (N:ℝ)<q)
    (ha : 0<a) (hb : 0<b) (hd : 0<δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (h : Profile N), Domain m h →
      (∀ᵐ x ∂volume, |h x|≤wt q x) → SubEq m q a b (a*δ/2) h →
      (∀ᵐ x ∂volume, h x ≤ η) → ∀ᵐ x ∂volume, h x ≤ δ*wt q x := by
  obtain ⟨C,hc,hnear⟩ := nearSmall hn hq
  obtain ⟨η,hp,hpoint⟩ := gapPoint hq ha hb hc hd
  refine ⟨η,hp,?_⟩
  intro h hh hu he hs
  let g := fun x => max 0 (h x-δ*wt q x)
  have hg : Domain m g := truncWeightDomain hn hm hq hh δ
  have hv : ∀ᵐ x ∂volume, 0 ≤ g x ∧ g x ≤ wt q x ∧ (0 < g x → 0 ≤ h x) := by
    filter_upwards [hu] with x hx
    have w := wt_pos q x
    have b := mul_pos hd w
    refine ⟨le_max_left _ _,max_le w.le ((sub_le_self _ b.le).trans ((le_abs_self _).trans hx)),?_⟩
    intro e
    have := (lt_max_iff.mp e).resolve_left (lt_irrefl _)
    exact b.le.trans (sub_pos.mp this).le
  have p := hs.mono fun x hx => hpoint h g x hx rfl
  have z := gap_zero hq hh hg hu hv he (hnear h hh δ hd hg (hv.mono fun _ hx=>hx.2.1))
    (p.mono fun _ hx=>hx.1)
  filter_upwards [p,z] with x hx hz
  exact hx.2 hz

end TF55
end
end UnitConjecturesTfcTf055BarrierEnd
