import Mathlib
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Delay

section

noncomputable section

open Set Filter
open scoped Topology

namespace AquilaSpline
namespace HardFloor

structure signedCumulative (G : ℝ → ℝ) : Prop where
  cont : ContinuousOn G (Ici 0)
  initial : ∀ x ∈ Icc 0 1, G x = 1
  deriv : ∀ x, 1 < x → HasDerivAt G (-(4/3 : ℝ)*G (x-1)/x) x

private theorem mono_segment {F D : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (D x) x) (hpos : ∀ x ∈ Ioo a b, 0 ≤ D x) :
    F a ≤ F b := by
  rcases hab.eq_or_lt with rfl | h
  · rfl
  obtain ⟨x,hx,hs⟩ := exists_hasDerivAt_eq_slope F D h hc hd
  have hh := hpos x hx
  rw [hs] at hh
  have hp := (le_div_iff₀ (sub_pos.mpr h)).mp hh
  simpa using hp

private theorem signedCumulative.interval {G : ℝ → ℝ} (g : signedCumulative G)
    {a b : ℝ} (ha : 0 ≤ a) : ContinuousOn G (Icc a b) :=
  g.cont.mono fun _ hx ↦ ha.trans hx.1

private theorem log_lower_fraction {t : ℝ} (ht : 1 ≤ t) : 2*(t-1)/(t+1) ≤ Real.log t := by
  let y := (t-1)/(t+1)
  have htp : 0 < t+1 := by linarith
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr ht) htp.le
  have hy' : y < 1 := (div_lt_one htp).mpr (by linarith)
  have he : (1+y)/(1-y) = t := by
    apply (div_eq_iff (sub_pos.mpr hy').ne').mpr
    dsimp [y]
    field_simp
    ring
  have hh := Real.sum_range_le_log_div hy hy' 1
  rw [he] at hh
  simp only [Finset.sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_zero, div_one] at hh
  dsimp [y] at hh
  rw [mul_div_assoc]
  linarith

private theorem log_three_halves : (405/1000 : ℝ) ≤ Real.log (3/2) := by
  have h := Real.sum_range_le_log_div (x := (1/5 : ℝ)) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

private theorem on_first {G : ℝ → ℝ} (g : signedCumulative G) {x : ℝ} (hx : x ∈ Icc 1 2) :
    G x = 1-(4/3)*Real.log x := by
  rcases hx.1.eq_or_lt with h | hx'
  · rw [← h, g.initial 1 (by constructor <;> norm_num), Real.log_one]
    ring
  let f := fun y ↦ G y+(4/3)*Real.log y
  have hc : ContinuousOn f (Icc 1 x) := (g.interval (by norm_num)).add <|
    continuousOn_const.mul (fun y hy ↦ (Real.continuousAt_log (by linarith [hy.1])).continuousWithinAt)
  have hd : ∀ y ∈ Ioo 1 x, HasDerivAt f 0 y := by
    intro y hy
    have hprev : G (y-1) = 1 := g.initial _ ⟨by linarith [hy.1], by linarith [hy.2, hx.2]⟩
    have hg := (g.deriv y hy.1).add ((Real.hasDerivAt_log (by linarith [hy.1] : y ≠ 0)).const_mul (4/3))
    rw [hprev] at hg
    convert hg using 1
    ring
  obtain ⟨y,hy,hs⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hx' hc hd
  have he := (eq_div_iff (sub_pos.mpr hx').ne').mp hs
  dsimp [f] at he
  rw [g.initial 1 ⟨by norm_num, le_rfl⟩, Real.log_one] at he
  linarith

private theorem first_range {G : ℝ → ℝ} (g : signedCumulative G) {x : ℝ} (hx : x ∈ Icc 1 2) :
    0 ≤ G x ∧ G x ≤ 1 := by
  rw [on_first g hx]
  have hl := Real.log_nonneg hx.1
  have hu := Real.log_le_log (by linarith [hx.1]) hx.2
  constructor <;> linarith [Real.log_two_lt_d9]

private theorem two_range {G : ℝ → ℝ} (g : signedCumulative G) :
    0 ≤ G 2 ∧ G 2 ≤ 2/25 := by
  rw [on_first g (show (2:ℝ) ∈ Icc 1 2 by constructor <;> norm_num)]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private theorem second_order {G : ℝ → ℝ} (g : signedCumulative G) {x y : ℝ}
    (hx : 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3) : G y ≤ G x := by
  have hn : (fun z ↦ -G z) x ≤ (fun z ↦ -G z) y := by
    apply mono_segment (D := fun z ↦ -(-(4/3)*G (z-1)/z)) hxy (g.interval (by linarith)).neg
    · intro z hz
      exact (g.deriv z (by linarith [hz.1])).neg
    · intro z hz
      have h := (first_range g (show z-1 ∈ Icc 1 2 by
        constructor <;> linarith [hz.1,hz.2])).1
      have hz' : 0 < z := by linarith [hz.1]
      exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) h) hz'.le)
  simpa using hn

private theorem three_lower {G : ℝ → ℝ} (g : signedCumulative G) : -(21/100 : ℝ) ≤ G 3 := by
  let F := fun z ↦ G z - ((20/9)*Real.log z+(64/9)/z)
  let D := fun z ↦ -(4/3)*G (z-1)/z-((20/9)*z⁻¹-((64/9)/z^2))
  have hc : ContinuousOn F (Icc 2 3) := by
    have hl : ContinuousOn Real.log (Icc (2:ℝ) 3) :=
      fun z hz ↦ (Real.continuousAt_log (by linarith [hz.1])).continuousWithinAt
    exact (g.interval (by norm_num)).sub ((continuousOn_const.mul hl).add
      (continuousOn_const.div continuousOn_id (fun z hz ↦ by dsimp; linarith [hz.1])))
  have hd (z) (hz : z ∈ Ioo (2:ℝ) 3) : HasDerivAt F (D z) z := by
    have hz' : z ≠ 0 := by linarith [hz.1]
    have h₁ := (Real.hasDerivAt_log hz').const_mul (20/9)
    have h₂ := (hasDerivAt_const z (64/9:ℝ)).div (hasDerivAt_id z) hz'
    convert (g.deriv z (by linarith [hz.1])).sub (h₁.add h₂) using 1
    all_goals first | rfl | (try simp [D]); ring
  have hD (z) (hz : z ∈ Ioo (2:ℝ) 3) : 0 ≤ D z := by
    have hz' : 0 < z := by linarith [hz.1]
    have hprev := on_first g (show z-1 ∈ Icc 1 2 by constructor <;> linarith [hz.1,hz.2])
    have hl := log_lower_fraction (show 1 ≤ z-1 by linarith [hz.1])
    rw [sub_add_cancel] at hl
    have hl' := (div_le_iff₀ hz').mp hl
    dsimp [D]
    rw [hprev]
    field_simp
    nlinarith
  have hm := mono_segment (by norm_num : (2:ℝ) ≤ 3) hc hd hD
  dsimp [F] at hm
  rw [on_first g (show (2:ℝ) ∈ Icc 1 2 by constructor <;> norm_num)] at hm
  have hlog := log_three_halves
  rw [Real.log_div (by norm_num) (by norm_num)] at hlog
  linarith [Real.log_two_lt_d9]

private theorem second_range {G : ℝ → ℝ} (g : signedCumulative G) {x : ℝ} (hx : x ∈ Icc 2 3) :
    -(21/100 : ℝ) ≤ G x ∧ G x ≤ 2/25 :=
  ⟨(three_lower g).trans (second_order g hx.1 hx.2 le_rfl),
    (second_order g le_rfl hx.1 hx.2).trans (two_range g).2⟩

private theorem third_range {G : ℝ → ℝ} (g : signedCumulative G) {x : ℝ} (hx : x ∈ Icc 3 4) :
    |G x| ≤ 1/4 := by
  have h3 := second_range g (show (3:ℝ) ∈ Icc 2 3 by constructor <;> norm_num)
  by_cases he : x = 3
  · subst x
    exact abs_le.mpr ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hx' : 3 < x := lt_of_le_of_ne hx.1 (Ne.symm he)
  obtain ⟨c,hc,hs⟩ := exists_hasDerivAt_eq_slope G (fun z ↦ -(4/3)*G (z-1)/z)
    hx' (g.interval (by norm_num)) (fun y hy ↦ g.deriv y (by linarith [hy.1]))
  have hprev := second_range g (show c-1 ∈ Icc 2 3 by constructor <;> linarith [hc.1,hc.2,hx.2])
  have hcle : 0 < c := by linarith [hc.1]
  have hl : -(8/225 : ℝ) ≤ -(4/3)*G (c-1)/c := by
    apply (le_div_iff₀ hcle).mpr
    nlinarith [hc.1,hprev.2]
  have hu : -(4/3 : ℝ)*G (c-1)/c ≤ 7/75 := by
    apply (div_le_iff₀ hcle).mpr
    nlinarith [hc.1,hprev.1]
  rw [hs] at hl hu
  replace hl := (le_div_iff₀ (sub_pos.mpr hx')).mp hl
  replace hu := (div_le_iff₀ (sub_pos.mpr hx')).mp hu
  exact abs_le.mpr ⟨by linarith [hx.2,h3.1], by linarith [hx.2,h3.2]⟩

private theorem derivative_at_right_max {F : ℝ → ℝ} {d v t : ℝ} (ht : t < v)
    (hm : ∀ x ∈ Icc t v, F x ≤ F v) (hd : HasDerivAt F d v) : 0 ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds]
      with x hx hxt
  have hx' : x < v := hx
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm x ⟨hxt.le,hx'.le⟩))
    (sub_nonpos.mpr hx'.le)

private theorem signedCumulative.small_four {G : ℝ → ℝ} (g : signedCumulative G)
    {x : ℝ} (hx : x ∈ Icc 2 4) : |G x| ≤ 1/4 := by
  rcases le_or_gt x 3 with h | h
  · have hh := second_range g ⟨hx.1,h⟩
    exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
  · exact third_range g ⟨h.le,hx.2⟩

theorem signedCumulative.bound {G : ℝ → ℝ} (g : signedCumulative G)
    {x : ℝ} (hx : 2 ≤ x) : |G x| ≤ 1/4 := by
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx)
    (g.interval (by norm_num : (0:ℝ) ≤ 2)).abs
  have hm {t : ℝ} (ht : t ∈ Icc 2 x) : |G t| ≤ |G y| := hmax ht
  suffices H : |G y| ≤ 1/4 from (hm ⟨hx,le_rfl⟩).trans H
  by_contra! H
  have hy4 : 4 < y := by
    by_contra! h
    exact (not_lt_of_ge (g.small_four ⟨hy.1,h⟩)) H
  have hm' (v) (hv : v ∈ Icc 2 y) : G v ^ 2 ≤ G y ^ 2 :=
    sq_le_sq.mpr (hm ⟨hv.1,hv.2.trans hy.2⟩)
  have hs := derivative_at_right_max (by linarith : (2:ℝ) < y) hm' ((g.deriv y (by linarith)).pow 2)
  have hy0 : 0 < y := by linarith
  have Hs : G y * G (y-1) ≤ 0 := by
    norm_num [div_eq_mul_inv] at hs
    have hsy := mul_nonpos_of_nonpos_of_nonneg hs hy0.le
    field_simp [hy0.ne'] at hsy
    nlinarith
  have hz : ∃ z ∈ Icc (y-1) y, G z = 0 := by
    have h := g.interval (by linarith : 0 ≤ y-1) (b := y)
    rcases mul_nonpos_iff.mp Hs with hp | hp
    · exact intermediate_value_Icc (by linarith) h ⟨hp.2,hp.1⟩
    · exact intermediate_value_Icc' (by linarith) h ⟨hp.1,hp.2⟩
  obtain ⟨z,hz,h0⟩ := hz
  have hzy : z < y := by
    apply lt_of_le_of_ne hz.2
    rintro rfl
    rw [h0, abs_zero] at H
    linarith
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope G (fun w ↦ -(4/3)*G (w-1)/w)
    hzy (g.interval (by linarith [hz.1])) (fun v hv ↦ g.deriv _ (by linarith [hz.1,hv.1]))
  rw [h0,sub_zero] at he
  have hc3 : 3 < c := by linarith [hc.1,hz.1]
  have hc0 : 0 < c := by linarith
  have ha := congr_arg abs he
  rw [abs_div, abs_mul, abs_div, abs_of_pos hc0, abs_of_pos (sub_pos.mpr hzy)] at ha
  norm_num at ha
  have hle := hm (show c-1 ∈ Icc 2 x by constructor <;> linarith [hc.2,hy.2])
  have hcM : 0 < |G y| := by linarith
  have hspan : y-z ≤ 1 := by linarith [hz.1]
  have hleft : (4/3 : ℝ)*|G (c-1)|/c ≤ (4/9)*|G y| := by
    apply (div_le_iff₀ hc0).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hc3.le) hcM.le]
  rw [ha] at hleft
  replace hleft := (div_le_iff₀ (sub_pos.mpr hzy)).mp hleft
  nlinarith [mul_nonneg (sub_nonneg.mpr hspan) hcM.le]

theorem signedCumulative.bound_density {G : ℝ → ℝ} (g : signedCumulative G)
    {η y : ℝ} (hη : 0 < η) (hy : 3*η ≤ y) : |-(4/3)*G (y/η-1)/y| ≤ 1/(3*y) := by
  have hy' : 0 < y := by linarith
  have ht : 2 ≤ y/η-1 := by
    have h := (le_div_iff₀ hη).mpr hy
    linarith
  rw [abs_div, abs_mul, abs_of_pos hy']
  norm_num
  calc
    _ ≤ (1/3)/y := div_le_div_of_nonneg_right (by linarith [g.bound ht]) hy'.le
    _ = _ := by ring

end HardFloor
end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory Finset

namespace AquilaSpline
namespace HardFloor

theorem signed_actual : signedCumulative (cumulative (-(4/3))) where
  cont := (cumulative_continuous _).continuousOn
  initial := fun _ hx ↦ cumulative_initial _ hx.2
  deriv := fun _ hx ↦ cumulative_deriv _ hx

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def hasCentralSubset (u : ι → ℝ) (L U : ℝ) : Prop :=
  ∃ J : Finset ι, (∑ j ∈ J, u j) ∈ Icc L U

omit [DecidableEq ι] in
theorem hasCentralSubset_measurable (L U : ℝ) : MeasurableSet {u : ι → ℝ | hasCentralSubset u L U} := by
  change MeasurableSet {u : ι → ℝ | ∃ J : Finset ι, (∑ j ∈ J, u j) ∈ Icc L U}
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro J
  apply measurableSet_Icc.preimage
  fun_prop

theorem hasCentralSubset_reindex {u : ι → ℝ} {L U : ℝ} (e : Equiv.Perm ι) :
    hasCentralSubset (u ∘ e) L U ↔ hasCentralSubset u L U := by
  constructor
  · rintro ⟨J,hJ⟩
    exact ⟨J.map e.toEmbedding, by simpa only [Finset.sum_map,Equiv.toEmbedding_apply,Function.comp_apply] using hJ⟩
  · rintro ⟨J,hJ⟩
    exact ⟨J.map e.symm.toEmbedding, by simpa only [Finset.sum_map,Function.comp_apply,
      Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using hJ⟩

omit [DecidableEq ι] in
theorem diff_zero_of_no_subset {u : ι → ℝ} {L U : ℝ} {f : ℝ → ℝ}
    (h : ¬hasCentralSubset u L U) (hs : Function.support f ⊆ Icc L U) : diff f u = 0 := by
  unfold diff
  apply Finset.sum_eq_zero
  intro J _
  have hn : f (∑ j ∈ J, u j) = 0 := by
    by_contra hp
    exact h ⟨J,hs hp⟩
  rw [hn,mul_zero]

theorem hasCentralSubset.contains {u : ι → ℝ} {L U : ℝ} (h : hasCentralSubset u L U)
    (ht : ∑ j, u j = L+U) (i : ι) : ∃ J : Finset ι, i ∈ J ∧ (∑ j ∈ J, u j) ∈ Icc L U := by
  obtain ⟨J,hJ⟩ := h
  by_cases hi : i ∈ J
  · exact ⟨J,hi,hJ⟩
  · refine ⟨univ \ J, by simp [hi], ?_⟩
    rw [sum_sdiff_eq_sub (subset_univ J),ht]
    exact ⟨by linarith [hJ.2], by linarith [hJ.1]⟩

theorem no_subset_large {u : ι → ℝ} {L U : ℝ} (ht : ∑ j, u j = L+U)
    (hn : ∀ j, 0 ≤ u j) (i : ι) (hi : U < u i) : ¬hasCentralSubset u L U := by
  intro h
  obtain ⟨J,hJ,hJ'⟩ := h.contains ht i
  have hp := Finset.single_le_sum (f := u) (fun j _ ↦ hn j) hJ
  linarith [hJ'.2]

theorem no_subset_small_total {u : ι → ℝ} {L U : ℝ} (ht : ∑ j, u j = L+U)
    (hn : ∀ j, 0 ≤ u j) (i : ι)
    (hz : ∑ j ∈ (univ.erase i).filter (fun j ↦ u j ≤ U-u i), u j < L-u i) :
    ¬hasCentralSubset u L U := by
  intro h
  obtain ⟨J,hi,hJ⟩ := h.contains ht i
  have hs := J.sum_erase_add u hi
  have hsub : J.erase i ⊆ (univ.erase i).filter (fun j ↦ u j ≤ U-u i) := by
    intro j hj
    obtain ⟨hne,hmem⟩ := mem_erase.mp hj
    have hp := Finset.single_le_sum (f := u) (fun k _ ↦ hn k) hj
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne,mem_univ _⟩,by linarith [hJ.2]⟩
  have hle := sum_le_sum_of_subset_of_nonneg (f := u) hsub (fun j _ _ ↦ hn j)
  linarith [hJ.1]

omit [Fintype ι] in
theorem short_total_caps {s : Finset ι} {u : ι → ℝ} {a m : ℝ}
    (hm : 0 ≤ m) (hfloor : ∀ j ∈ s, m ≤ u j) (hs : 3 ≤ s.card)
    (ht : ∑ j ∈ s, u j < a+2*m) : ∀ i ∈ s, u i < a := by
  intro i hi
  have hcard : 2 ≤ (s.erase i).card := by rw [card_erase_of_mem hi]; omega
  have hc : (2:ℝ) ≤ ((s.erase i).card : ℝ) := by exact_mod_cast hcard
  have h := Finset.sum_le_sum (f := fun _ : ι ↦ m) (g := u) (s := s.erase i)
    (fun j hj ↦ hfloor j (mem_erase.mp hj).2)
  simp only [sum_const, nsmul_eq_mul] at h
  have he := s.sum_erase_add u hi
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) hm]

theorem medium_pair_integral {a y b : ℝ} (ha : 0 < y-a) (hy : y ≤ 2*a) :
    (∫ t in (y-a)..a, b^2/(2*(t*(y-t)))) = b^2/y*Real.log (a/(y-a)) := by
  have ha' : 0 < a := by linarith
  have hy' : 0 < y := by linarith
  have hab : y-a ≤ a := by linarith
  let f := fun t ↦ b^2/(2*y)*(Real.log t-Real.log (y-t))
  have hp {t : ℝ} (ht : t ∈ uIcc (y-a) a) : 0 < t ∧ 0 < y-t := by
    rw [uIcc_of_le hab] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd (t : ℝ) (ht : t ∈ uIcc (y-a) a) : HasDerivAt f (b^2/(2*(t*(y-t)))) t := by
    have hh := hp ht
    have hlog := ((hasDerivAt_const t y).sub (hasDerivAt_id t)).log hh.2.ne'
    have hj := ((Real.hasDerivAt_log hh.1.ne').sub hlog).const_mul (b^2/(2*y))
    change HasDerivAt f (b^2/(2*y)*(t⁻¹-(0-1)/(y-t))) t at hj
    convert hj using 1
    field_simp [hh.1.ne',hh.2.ne',hy'.ne']
    ring
  have hc : ContinuousOn (fun t ↦ b^2/(2*(t*(y-t)))) (uIcc (y-a) a) := by
    apply continuousOn_const.div (continuousOn_const.mul (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)))
    intro t ht
    change 2*(t*(y-t)) ≠ (0 : ℝ)
    exact mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (mul_ne_zero (hp ht).1.ne' (hp ht).2.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  dsimp [f]
  rw [sub_sub_cancel,Real.log_div ha'.ne' ha.ne']
  ring

end HardFloor
end AquilaSpline

end
end
