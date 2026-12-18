import Mathlib
open Filter Set
open scoped Classical Topology
namespace Arctan95
noncomputable section

def f (t : ℝ) := Real.arctan t / t

lemma fpos {t : ℝ} (ht : 0 < t) : 0 < f t := div_pos (Real.arctan_pos.mpr ht) ht

lemma flt {t : ℝ} (ht : 0 < t) : f t < 1 := (div_lt_one ht).mpr (Real.arctan_lt_self ht)

lemma f_cont : ContinuousOn f (Ioi 0) :=
  Real.continuous_arctan.continuousOn.div continuousOn_id (fun _ h => ne_of_gt h)

lemma aux {t : ℝ} (ht : 0 < t) : t < (1+t^2)*Real.arctan t := by
  let g := fun s : ℝ => (1+s^2)*Real.arctan s - s
  have hg : StrictMonoOn g (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by unfold g; fun_prop)
    rw [interior_Ici]
    intro s hs
    have hd : HasDerivAt g (2*s*Real.arctan s) s := by
      convert ((((hasDerivAt_id' s).pow 2).const_add 1).mul
        (Real.hasDerivAt_arctan s)).sub (hasDerivAt_id' s) using 1
      simp only [Pi.pow_apply]
      field_simp
      ring
    rw [hd.deriv]
    exact mul_pos (mul_pos (by norm_num) hs) (Real.arctan_pos.mpr hs)
  have h := hg (show (0:ℝ) ∈ Ici (0:ℝ) from le_refl (0:ℝ)) (show t ∈ Ici (0:ℝ) from ht.le) ht
  simpa [g,sub_pos] using h

lemma anti : StrictAntiOn f (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) f_cont
  rw [interior_Ioi]
  intro s hs
  have hs' : 0 < s := hs
  change deriv (Real.arctan / fun x : ℝ => x) s < 0
  rw [((Real.hasDerivAt_arctan s).div (hasDerivAt_id' s) hs'.ne').deriv]
  apply div_neg_of_neg_of_pos _ (by positivity)
  rw [sub_neg, mul_one, div_mul_eq_mul_div,one_mul, div_lt_iff₀ (by positivity), mul_comm]
  exact aux hs'

lemma f0 : Tendsto f (𝓝[>] 0) (𝓝 1) := by
  unfold f
  simpa [smul_eq_mul,div_eq_inv_mul] using
    (Real.hasDerivAt_arctan 0).tendsto_slope_zero_right

lemma ftop : Tendsto f atTop (𝓝 0) :=
  Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.div_atTop tendsto_id

lemma exists_root (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    ∃ t ∈ Ioi 0, f t = x := by
  obtain ⟨a,ha,ha'⟩ := (eventually_mem_nhdsWithin.and (f0.eventually_const_lt hx.2)).exists
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop a).and (ftop.eventually_lt_const hx.1)).exists
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo' hb.le
    (f_cont.mono (fun _ ht => lt_of_lt_of_le (show 0 < a from ha) ht.1)) (show x ∈ Ioo (f b) (f a) from ⟨hb',ha'⟩)
  exact ⟨t,lt_trans (show 0 < a from ha) ht.1,he⟩

lemma cube : Tendsto (fun t => t^3/(t-Real.arctan t)) (𝓝[>] 0) (𝓝 3) := by
  apply HasDerivAt.lhopital_zero_right_on_Ioo
    (f':=fun t => 3*t^2) (g':=fun t => t^2/(1+t^2)) zero_lt_one
  · intro t _
    convert (hasDerivAt_id' t).pow 3 using 1
    norm_num
  · intro t _
    convert (hasDerivAt_id' t).sub (Real.hasDerivAt_arctan t) using 1
    field_simp
    ring
  · intro t ht
    have : 0 < t := ht.1
    positivity
  · simpa using (show Continuous (fun t : ℝ => t^3) by fun_prop).continuousAt
      (x:=0) |>.continuousWithinAt (s:=Ioi 0) |>.tendsto
  · simpa using (show Continuous (fun t : ℝ => t-Real.arctan t) by fun_prop).continuousAt
      (x:=0) |>.continuousWithinAt (s:=Ioi 0) |>.tendsto
  · have he : Tendsto (fun t : ℝ => 3*(1+t^2)) (𝓝[>] 0) (𝓝 3) := by
      simpa using (show Continuous (fun t : ℝ => 3*(1+t^2)) by fun_prop).continuousAt
        (x:=0) |>.continuousWithinAt (s:=Ioi 0) |>.tendsto
    apply he.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : 0 < t := ht
    field_simp

def v (x : ℝ) := if hx : x ∈ Ioo (0:ℝ) 1 then (exists_root x hx).choose else 0
lemma spec {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < v x ∧ f (v x)=x := by
  rw [v,dite_eq_left hx]
  exact (exists_root x hx).choose_spec
lemma root {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : x*v x = Real.arctan (v x) :=
  ((div_eq_iff (spec hx).1.ne').mp (spec hx).2).symm
lemma eq_iff {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    x*t = Real.arctan t ↔ t = -v x ∨ t = 0 ∨ t = v x := by
  constructor
  · intro h
    rcases lt_trichotomy t 0 with h'|h'|h'
    · left
      have he : f (-t) = x := (div_eq_iff (neg_pos.mpr h').ne').mpr
        (by rw [Real.arctan_neg,←h,mul_neg])
      exact neg_eq_iff_eq_neg.mp (anti.injOn (neg_pos.mpr h') (spec hx).1
        (he.trans (spec hx).2.symm))
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (anti.injOn h' (spec hx).1
        (((div_eq_iff h'.ne').mpr h.symm).trans (spec hx).2.symm)))
  · rintro (rfl|rfl|rfl) <;> simp [root hx]

lemma vanti : StrictAntiOn v (Ioo 0 1) := by
  intro x hx y hy h
  apply (anti.lt_iff_gt (a:=v x) (b:=v y) (spec hx).1 (spec hy).1).mp
  rwa [(spec hx).2,(spec hy).2]

lemma lim0 : Tendsto (fun x => x*v x) (𝓝[>] 0) (𝓝 (Real.pi/2)) := by
  have hv : Tendsto v (𝓝[>] 0) atTop := by
    apply tendsto_atTop.mpr
    intro b
    have hb : 0 < max b 1 := zero_lt_one.trans_le (le_max_right _ _)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, Ioo_mem_nhdsGT (fpos hb)] with x hx he
    apply (le_max_left b 1).trans
    apply (anti.le_iff_ge (a:=v x) (b:=max b 1) (spec hx).1 hb).mp
    rw [(spec hx).2]
    exact he.2.le
  apply ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hv).congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  exact (root hx).symm

lemma lim1 : Tendsto (fun x => v x/Real.sqrt (1-x)) (𝓝[<] 1) (𝓝 (Real.sqrt 3)) := by
  have hv : Tendsto v (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff,tendsto_order]
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a ha
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      exact ha.trans (spec hx).1
    · intro b hb
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one,Ioo_mem_nhdsLT (flt hb)] with x hx he
      apply (anti.lt_iff_gt (a:=b) (b:=v x) hb (spec hx).1).mp
      rw [(spec hx).2]
      exact he.1
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      exact (spec hx).1
  apply (cube.comp hv).sqrt.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  have h : v x - Real.arctan (v x) = v x * (1-x) := by rw [←root hx]; ring
  change Real.sqrt ((v x)^3/(v x-Real.arctan (v x))) = _
  rw [h,show (v x)^3 = v x*(v x)^2 by ring,mul_div_mul_left _ _ (spec hx).1.ne',
    Real.sqrt_div (sq_nonneg _) _,Real.sqrt_sq (spec hx).1.le]
end
 
end Arctan95

theorem Conjectures.TriangleLogSaving.Am95a : (open MeasureTheory in
open scoped Classical in
∃ v : ℝ → ℝ,
 (∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < v x ∧ ∀ t : ℝ,
   (x*t = Real.arctan t ↔ t = -v x ∨ t = 0 ∨ t = v x)) ∧
 StrictAntiOn v (Set.Ioo 0 1) ∧
 Filter.Tendsto (fun x => x*v x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi/2)) ∧
 Filter.Tendsto (fun x => v x/Real.sqrt (1-x)) (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.sqrt 3))) := by
  exact ⟨Arctan95.v,fun _ hx => ⟨(Arctan95.spec hx).1, Arctan95.eq_iff hx⟩,
    Arctan95.vanti,Arctan95.lim0,Arctan95.lim1⟩
