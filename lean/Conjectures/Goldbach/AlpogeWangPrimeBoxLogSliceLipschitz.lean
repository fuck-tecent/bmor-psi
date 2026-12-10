import Mathlib

/-!
# Uniform Lipschitz bound for a prime-box slice

The increase of a translated reciprocal cutoff can only occur in
the interval crossing its lower endpoint. Its integral is unchanged
by translation, so this controls the full absolute difference. In
the slice integral, keep one variable for this estimate and bound
the other factors by their one-dimensional masses.
-/

open MeasureTheory Set

namespace PrimeBoxSlice

private noncomputable def cut (l u x : ℝ) := if x ∈ Ico l u then x⁻¹ else 0

private lemma basic {lo hi l u : ℝ} (h0 : 0 < lo) (hh : lo ≤ hi) (hl : lo ≤ l) (hu : u ≤ hi) :
    Measurable (cut l u) ∧ Integrable (cut l u) ∧
    (∀ x, 0 ≤ cut l u x ∧ cut l u x ≤ lo⁻¹) ∧
    (∫ x, cut l u x) ≤ (hi-lo)/lo := by
  have meas : Measurable (cut l u) :=
    Measurable.ite measurableSet_Ico (measurable_id.inv) measurable_const
  have hb (x : ℝ) : 0 ≤ cut l u x ∧ cut l u x ≤ lo⁻¹ := by
    unfold cut
    split_ifs with hx
    · have h := hl.trans hx.1
      exact ⟨inv_nonneg.mpr (h0.le.trans h), by simpa only [one_div] using one_div_le_one_div_of_le h0 h⟩
    · exact ⟨le_rfl, by positivity⟩
  let g := (Ico lo hi).indicator (fun _ => lo⁻¹)
  have hg : Integrable g := (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator
    measurableSet_Ico
  have le (x : ℝ) : cut l u x ≤ g x := by
    by_cases hx : x ∈ Ico lo hi
    · rw [show g x = lo⁻¹ from indicator_of_mem hx _]
      exact (hb x).2
    · have h : x ∉ Ico l u := fun h => hx ⟨hl.trans h.1, h.2.trans_le hu⟩
      simp [g,cut,h,hx]
  have hi' : Integrable (cut l u) := by
    refine hg.mono' meas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
    exact le x
  refine ⟨meas, hi', hb, (integral_mono hi' hg le).trans_eq ?_⟩
  unfold g
  rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul, Real.volume_real_Ico_of_le hh]
  ring

private lemma move {lo l u : ℝ} (h0 : 0 < lo) (hl : lo ≤ l)
    (hi : Integrable (cut l u)) (hb : ∀ x, 0 ≤ cut l u x ∧ cut l u x ≤ lo⁻¹)
    (p q : ℝ) (hp : q ≤ p) :
    (∫ x : ℝ, |cut l u (p-x)-cut l u (q-x)|) ≤ 2 * lo⁻¹ * (p-q) := by
  let J := Ico (l-(p-q)) l
  let w := J.indicator (fun _ => 2*lo⁻¹)
  have hw : Integrable w :=
    (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico
  have ht (x : ℝ) : cut l u (x+(p-q)) - cut l u x ≤ w x / 2 := by
    by_cases hx : x ∈ J
    · rw [show w x = 2*lo⁻¹ from indicator_of_mem hx _]
      linarith [(hb x).1,(hb (x+(p-q))).2]
    rw [show w x = 0 from indicator_of_notMem hx _, zero_div, sub_nonpos]
    by_cases hy : x+(p-q) ∈ Ico l u
    · have hxl : l ≤ x := le_of_not_gt (fun h => hx ⟨by linarith [hy.1],h⟩)
      have hx' : x ∈ Ico l u := ⟨hxl,by linarith [hy.2]⟩
      simp only [cut, hx', hy, ↓reduceIte]
      simpa only [one_div] using one_div_le_one_div_of_le (h0.trans_le (hl.trans hxl))
        (show x ≤ x+(p-q) by linarith)
    · rw [show cut l u (x+(p-q)) = 0 by simp [cut,hy]]
      exact (hb _).1
  have hgap (x : ℝ) : |cut l u (p-x) - cut l u (q-x)| ≤
      w (q-x) - (cut l u (p-x) - cut l u (q-x)) := by
    have h := ht (q-x)
    rw [show q-x+(p-q) = p-x by ring] at h
    have hw' : 0 ≤ w (q-x) := by
      by_cases hx : q-x ∈ J
      · rw [show w (q-x) = 2*lo⁻¹ from indicator_of_mem hx _]
        positivity
      · rw [show w (q-x) = 0 from indicator_of_notMem hx _]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hd : Integrable (fun x => cut l u (p-x) - cut l u (q-x)) :=
    (hi.comp_sub_left p).sub (hi.comp_sub_left q)
  refine (integral_mono hd.abs ((hw.comp_sub_left q).sub hd) hgap).trans_eq ?_
  simp only [Pi.sub_apply]
  rw [integral_sub (hw.comp_sub_left q) hd, integral_sub (hi.comp_sub_left p) (hi.comp_sub_left q),
    integral_sub_left_eq_self, integral_sub_left_eq_self, integral_sub_left_eq_self,
    sub_self, sub_zero]
  unfold w J
  rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul,
    Real.volume_real_Ico_of_le (by linarith)]
  ring

private lemma split_first {k : ℕ} {f : (Fin (k+1) → ℝ) → ℝ} (h : Integrable f) :
    (∫ z : Fin (k+1) → ℝ, f z) =
    ∫ y : Fin k → ℝ, ∫ x : ℝ, f (Fin.cons x y) := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm
  have hi := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr h
  rw [← mp.integral_comp']
  refine (integral_prod_symm _ hi).trans ?_
  simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq]

private lemma mass {k : ℕ} {f : Fin k → ℝ → ℝ} {B : ℝ}
    (hn : ∀ i x, 0 ≤ f i x) (hb : ∀ i, (∫ x, f i x) ≤ B) :
    (∫ z : Fin k → ℝ, ∏ i, f i (z i)) ≤ B^k := by
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ => ℝ) f]
  refine (Finset.prod_le_prod₀ (fun i _ => integral_nonneg (hn i))
    (fun i _ => hb i)).trans_eq ?_
  simp

end PrimeBoxSlice

open PrimeBoxSlice

theorem Conjectures.Goldbach.AlpogeWangPrimeBoxLogSliceLipschitz : (by
  classical
  exact
    ∀ (k : ℕ) (lo hi : ℝ) (l u : Fin (k+2) → ℝ),
      0 < lo → lo < hi → (∀ i, lo ≤ l i ∧ l i ≤ u i ∧ u i ≤ hi) →
      let a := fun i (x : ℝ) => if x ∈ Set.Ico (l i) (u i) then x⁻¹ else 0
      let G := fun s : ℝ =>
        ∫ z : (Fin (k+1) → ℝ),
          a (Fin.last (k+1)) (s-∑ i, z i) * ∏ i : Fin (k+1), a i.castSucc (z i)
      (∀ s, 0 ≤ G s ∧ G s ≤ lo⁻¹*((hi-lo)/lo)^(k+1)) ∧
      (∀ s t, |G s-G t| ≤ (2/lo^2)*((hi-lo)/lo)^k*|s-t|)) := by

  intro k lo hi l u hlo hhi h a G
  let B := (hi-lo)/lo
  let L := Fin.last (k+1)
  have hbasic (i : Fin (k+2)) : Measurable (a i) ∧ Integrable (a i) ∧
      (∀ x, 0 ≤ a i x ∧ a i x ≤ lo⁻¹) ∧ (∫ x, a i x) ≤ B :=
    basic hlo hhi.le (h i).1 (h i).2.2
  have hn (i : Fin (k+2)) (x : ℝ) := ((hbasic i).2.2.1 x).1
  have hb (i : Fin (k+2)) (x : ℝ) := ((hbasic i).2.2.1 x).2
  let p := fun z : Fin (k+1) → ℝ => ∏ i, a i.castSucc (z i)
  let q := fun z : Fin k → ℝ => ∏ i, a i.succ.castSucc (z i)
  have ip : Integrable p :=
    Integrable.fintype_prod (μ := fun _ => volume)
      (f := fun i : Fin (k+1) => a i.castSucc) (fun i => (hbasic _).2.1)
  have iq : Integrable q :=
    Integrable.fintype_prod (μ := fun _ => volume)
      (f := fun i : Fin k => a i.succ.castSucc) (fun i => (hbasic _).2.1)
  have np (z) : 0 ≤ p z := Finset.prod_nonneg (fun _ _ => hn _ _)
  have nq (z) : 0 ≤ q z := Finset.prod_nonneg (fun _ _ => hn _ _)
  let f := fun (s : ℝ) (z : Fin (k+1) → ℝ) => a L (s - ∑ i, z i) * p z
  have hf (s : ℝ) : Integrable (f s) := by
    refine ip.bdd_mul (c := lo⁻¹)
      (((hbasic L).1.comp (show Measurable (fun z : Fin (k+1) → ℝ => s - ∑ i, z i)
        by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hn _ _)]
    exact hb _ _
  constructor
  · intro s
    change 0 ≤ (∫ z, f s z) ∧ (∫ z, f s z) ≤ lo⁻¹ * B^(k+1)
    refine ⟨integral_nonneg (fun z => mul_nonneg (hn _ _) (np z)), ?_⟩
    have hm : (∫ z, p z) ≤ B^(k+1) :=
      mass (f := fun i : Fin (k+1) => a i.castSucc)
        (fun _ _ => hn _ _) (fun i => (hbasic _).2.2.2)
    refine (integral_mono (hf s) (ip.const_mul lo⁻¹)
      (fun z => mul_le_mul_of_nonneg_right (hb L _) (np z))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  have lip (s t : ℝ) (hst : t ≤ s) :
      |G s - G t| ≤ 2/lo^2 * B^k * (s-t) := by
    let D := 2*lo⁻¹*(s-t)
    have hD : 0 ≤ D := by unfold D; exact mul_nonneg (by positivity) (sub_nonneg.mpr hst)
    have hd : Integrable (fun z => |f s z - f t z|) := ((hf s).sub (hf t)).abs
    change |(∫ z, f s z) - ∫ z, f t z| ≤ _
    rw [← integral_sub (hf s) (hf t)]
    refine abs_integral_le_integral_abs.trans ?_
    rw [split_first hd]
    have inner (y : Fin k → ℝ) :
        (∫ x : ℝ, |f s (Fin.cons x y) - f t (Fin.cons x y)|) ≤ D * lo⁻¹ * q y := by
      let c := ∑ i, y i
      let r := fun x => |a L (s-c-x) - a L (t-c-x)|
      have ir : Integrable r := (((hbasic L).2.1.comp_sub_left (s-c)).sub
        ((hbasic L).2.1.comp_sub_left (t-c))).abs
      have hr : (∫ x, r x) ≤ D := by
        have he := move hlo (h L).1 (hbasic L).2.1 (hbasic L).2.2.1
          (s-c) (t-c) (by linarith)
        rw [sub_sub_sub_cancel_right] at he
        exact he
      refine (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
        ((ir.mul_const lo⁻¹).mul_const (q y)) ?_).trans ?_
      · filter_upwards with x
        simp only [f, p, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [← sub_mul, abs_mul, abs_of_nonneg (mul_nonneg (hn _ _) (nq y))]
        rw [show s - (x + ∑ i, y i) = s-c-x by unfold c; ring,
          show t - (x + ∑ i, y i) = t-c-x by unfold c; ring]
        change r x * (a _ x * q y) ≤ r x * lo⁻¹ * q y
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hb _ _) (abs_nonneg _)) (nq y)
      · rw [integral_mul_const, integral_mul_const]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (by positivity)) (nq y)
    refine (integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun y => integral_nonneg (fun x => abs_nonneg _)))
      (iq.const_mul (D * lo⁻¹)) (Filter.Eventually.of_forall inner)).trans ?_
    rw [integral_const_mul]
    have hm : (∫ z, q z) ≤ B^k :=
      mass (f := fun i : Fin k => a i.succ.castSucc)
        (fun _ _ => hn _ _) (fun i => (hbasic _).2.2.2)
    refine (mul_le_mul_of_nonneg_left hm (mul_nonneg hD (by positivity))).trans_eq ?_
    unfold D
    ring
  intro s t
  rcases le_total t s with hst|hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact lip s t hst
  · rw [abs_sub_comm (G s), abs_sub_comm s, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact lip t s hst
