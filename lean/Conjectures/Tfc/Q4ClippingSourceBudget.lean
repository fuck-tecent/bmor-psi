import Mathlib

open MeasureTheory

private theorem clip_taylor (f g : ℝ → ℝ) (hf : ∀ z, HasDerivAt f (g z) z)
    (hg : ∀ z w, |g z-g w| ≤ 10*|z-w|) (a b : ℝ) :
    |f b-f a-g a*(b-a)| ≤ 5*(b-a)^2 := by
  let u := b-a
  let R := fun t : ℝ => f (a+t*u)-g a*(t*u)
  let R' := fun t : ℝ => (g (a+t*u)-g a)*u
  have hR : ∀ t, HasDerivAt R (R' t) t := by
    intro t
    dsimp [R,R']
    have hm := (hasDerivAt_id' t).mul_const u
    rw [sub_mul]
    simpa using! ((hf _).comp t (hm.const_add a)).sub (hm.const_mul (g a))
  have hd (t : ℝ) (ht : 0 ≤ t) : |R' t| ≤ 10*t*u^2 := by
    have hh := mul_le_mul_of_nonneg_right (hg (a+t*u) a) (abs_nonneg u)
    dsimp [R']
    rw [abs_mul]
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht] at hh
    exact hh.trans_eq (by rw [← sq_abs u]; ring)
  have hle (e : ℝ) (he : |e| = 1) : e*(R 1-R 0) ≤ 5*u^2 := by
    let W := fun t : ℝ => 5*t^2*u^2-e*R t
    have hw : ∀ t, HasDerivAt W (10*t*u^2-e*R' t) t := by
      intro t
      convert ((((hasDerivAt_id' t).pow 2).const_mul 5).mul_const (u^2)).sub
        ((hR t).const_mul e) using 1
      ring
    have hmono : MonotoneOn W (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun t _ => (hw t).continuousAt.continuousWithinAt)
        (fun t _ => (hw t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [(hw t).deriv]
      have he' := le_abs_self (e*R' t)
      rw [abs_mul,he,one_mul] at he'
      exact sub_nonneg.mpr (he'.trans (hd t (interior_subset ht)))
    have h := hmono (show (0:ℝ) ∈ Set.Ici 0 by simp) (show (1:ℝ) ∈ Set.Ici 0 by simp) zero_le_one
    dsimp [W] at h
    linarith only [h]
  have h := hle 1 (by norm_num)
  have h' := hle (-1) (by norm_num)
  simp only [R,u,one_mul,zero_mul,mul_zero,add_zero,sub_zero,add_sub_cancel] at h h'
  rw [abs_le]
  constructor <;> linarith only [h,h']

private theorem clip_bridge {z W F M a : ℝ} (hz : 0 < z) (hm : 0 ≤ M)
    (hf : |W| ≤ F) (hh : |z*W| ≤ a*(1+M)) : |W| - a/z ≤ F*M := by
  rw [abs_mul,abs_of_pos hz] at hh
  by_cases h : a/z ≤ |W|
  · have he : |W| ≤ a/z*(1+M) := by
      apply le_of_mul_le_mul_left _ hz
      rwa [← mul_assoc,mul_div_cancel₀ _ hz.ne']
    linarith only [he,mul_le_mul_of_nonneg_right (h.trans hf) hm]
  · exact (sub_nonpos.mpr (le_of_not_ge h)).trans (mul_nonneg ((abs_nonneg W).trans hf) hm)

theorem Conjectures.Tfc.Q4ClippingSourceBudget : (by
  classical
  exact
    ∀ (I : Type) [MeasurableSpace I] (μ : MeasureTheory.Measure I) (v W : I → ℝ)
      (n n' : I → ℝ → ℝ) (S : Fin 384 → Set I) (F H L : Fin 384 → ℝ),
      (∀ x, 0 < v x ∧ v x < 1) →
      (∀ x z, HasDerivAt (n x) (n' x z) z) →
      (∀ x z w, |n' x z-n' x w| ≤ 10*|z-w|) →
      (∀ x, ∃ j, x ∈ S j) →
      (∀ j, MeasurableSet (S j) ∧ (μ (S j)).toReal ≤ 2/384 ∧ μ (S j) ≠ ⊤ ∧
        0 ≤ F j ∧ ∀ x ∈ S j, |W x| ≤ F j ∧ |v x*W x| ≤ H j ∧ |(1-v x)*W x| ≤ L j) →
      let cut := fun x =>
        let b := min (3/v x) ((12/25)/(1-v x))
        max (-b) (min b (W x))
      let q := fun x => (n x (W x)-n x (cut x)-n' x (cut x)*(W x-cut x))^2
      let d := fun j => F j * max 0 (max (H j/3-1) (25*L j/12-1))
      MeasureTheory.Integrable q μ →
      (∫ x, q x ∂μ) ≤ (2/384)*Finset.univ.sum (fun j => (5*(d j)^2)^2)) := by
  classical
  intro I _ μ v W n n' S F H L hv hn hl hc hs cut q d hq
  let g (j : Fin 384) := (S j).indicator (fun _ => (5*(d j)^2)^2)
  have hg (j : Fin 384) (_ : j ∈ Finset.univ) : Integrable (g j) μ := by
    apply (integrable_indicator_iff (hs j).1).mpr
    exact integrableOn_const (hs j).2.2.1
  have hb (x : I) : q x ≤ ∑ j, g j x := by
    obtain ⟨j,hj⟩ := hc x
    refine le_trans (b := g j x) ?_ (Finset.single_le_sum
      (f := fun i => g i x) (fun i _ => ?_) (Finset.mem_univ j))
    · dsimp [g]
      rw [Set.indicator_of_mem hj]
      obtain ⟨hw,hh,hl'⟩ := (hs j).2.2.2.2 x hj
      let M := max 0 (max (H j/3-1) (25*L j/12-1))
      have hm : 0 ≤ M := le_max_left _ _
      have hm1 : H j/3-1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have hm2 : 25*L j/12-1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      have h1 : |W x| - 3/v x ≤ d j :=
        clip_bridge (hv x).1 hm hw (by linarith only [hh,hm1])
      have h2 : |W x| - (12/25)/(1-v x) ≤ d j :=
        clip_bridge (sub_pos.mpr (hv x).2) hm hw (by linarith only [hl',hm2])
      have hd : 0 ≤ d j := mul_nonneg (hs j).2.2.2.1 hm
      have hcut : |W x-cut x| ≤ d j := by
        rw [abs_le]
        dsimp [cut]
        grind [le_abs_self,neg_le_abs]
      exact (sq_le_sq.mpr (by
        rw [abs_of_nonneg (show 0 ≤ 5*(d j)^2 by positivity)]
        exact (clip_taylor (n x) (n' x) (hn x) (hl x) (cut x) (W x)).trans
          (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hcut.trans (le_abs_self _))) (by norm_num))))
    · exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  refine (integral_mono hq (integrable_finsetSum _ hg) hb).trans ?_
  rw [integral_finsetSum _ hg,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  dsimp [g]
  rw [integral_indicator_const _ (hs j).1,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hs j).2.1 (sq_nonneg _)
