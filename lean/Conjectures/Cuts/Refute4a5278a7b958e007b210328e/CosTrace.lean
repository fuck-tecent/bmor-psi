import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.CosGrid

open scoped Classical
open MeasureTheory Set Filter Real
noncomputable section
namespace Shift18.CosGrid

theorem zero_iff {P B σ : ℝ} (hB : 0 < B) (z : ℂ) :
    cosPart P B σ z = 0 ↔ ∃ k : ℤ, z = (pt P B σ k : ℂ) := by
  rw [cosPart, Complex.cos_eq_zero_iff]
  apply exists_congr
  intro k
  have e : (P:ℂ)+(B:ℂ)*pt P B σ k+(σ:ℂ) = (2*(k:ℂ)+1)*(Real.pi:ℂ)/2 := by
    have er : P+B*pt P B σ k+σ = (2*(k:ℝ)+1)*π/2 := by
      rw [phase P B σ hB k];ring
    exact_mod_cast er
  rw [←e,add_left_inj,add_right_inj]
  exact mul_right_inj' (Complex.ofReal_ne_zero.mpr hB.ne')

theorem simple {P B σ : ℝ} (hB : 0 < B) {z : ℂ} (hz : cosPart P B σ z = 0) :
    analyticOrderNatAt (cosPart P B σ) z = 1 := by
  have ha : AnalyticAt ℂ (cosPart P B σ) z := by unfold cosPart; fun_prop
  have hd : HasDerivAt (fun w : ℂ => (P:ℂ)+B*w+σ) (B:ℂ) z := by
    simpa using (((hasDerivAt_id' (𝕜 := ℂ) z).const_mul (B:ℂ)).const_add (P:ℂ)).add_const (σ:ℂ)
  have ht : deriv (cosPart P B σ) z ≠ 0 := by
    have he := Complex.sin_sq_add_cos_sq ((P:ℂ)+B*z+σ)
    unfold cosPart at hz ⊢
    rw [hd.ccos.deriv]
    apply mul_ne_zero _ (Complex.ofReal_ne_zero.mpr hB.ne')
    intro h
    rw [neg_eq_zero] at h
    rw [h,hz] at he
    norm_num at he
  rw [analyticOrderNatAt,ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz ht]
  rfl

lemma idx_inj (P B σ : ℝ) (hB : 0 < B) :
    Function.Injective (fun k : ℤ => (pt P B σ k : ℂ)) := by
  intro i j h
  have he := congrArg (idx P B) (Complex.ofReal_injective h)
  rw [idx_pt P B σ hB,idx_pt P B σ hB,sub_left_inj] at he
  exact_mod_cast he

lemma trace_zero {P B σ : ℝ} (z : ℂ) (h : cosPart P B σ z ≠ 0) :
    analyticOrderNatAt (cosPart P B σ) z = 0 := by
  have ha : AnalyticAt ℂ (cosPart P B σ) z := by unfold cosPart;fun_prop
  rw [analyticOrderNatAt,ha.analyticOrderAt_eq_zero.mpr h]
  rfl

lemma trace_grid (P B L h : ℝ) {σ : ℝ} (hs : σ ∈ seg) (hB : 0 < B) :
    T L h (cosPart P B σ) =
     ∑ k ∈ s P B, if (pt P B σ k:ℂ) ∈ D L then w L h (pt P B σ k) else 0 := by
  let r := fun k : ℤ => (pt P B σ k:ℂ)
  unfold T Mesh12.Jensen.trace
  rw [finsum_eq_sum_of_support_subset _ (s := (s P B).image r) ?_,
    Finset.sum_image (idx_inj P B σ hB).injOn]
  · apply Finset.sum_congr rfl
    intro k hk
    have hh := simple (P := P) (σ := σ) hB ((zero_iff (P := P) (σ := σ) hB _).mpr ⟨k,rfl⟩)
    simp [hh]
  · intro z hz
    rw [Function.mem_support] at hz
    by_cases hd : z ∈ D L
    · rw [ite_eq_left hd] at hz
      have h : cosPart P B σ z = 0 := by
        by_contra h
        simp [trace_zero _ h] at hz
      obtain ⟨k,rfl⟩ := (zero_iff hB _).mp h
      have hp : |pt P B σ k| ≤ 7 := by simpa using hd.1
      exact Finset.mem_image.mpr ⟨k,point_mem P B hB hs k hp,rfl⟩
    · simp [hd] at hz

lemma w_real (L h x : ℝ) :
    w L h (x:ℂ) = (g (x+h):ℂ) * e (L*x) := by
  unfold w Mesh12.w Mesh12.h Mesh12.g g e
  simp [sub_neg_eq_add]

def sumG (P B L h σ : ℝ) : ℂ :=
  ∑ k ∈ s P B, (g (pt P B σ k+h):ℂ) * e (L*pt P B σ k)

lemma trace_eq (P B L h : ℝ) {σ : ℝ} (hs : σ ∈ seg)
    (hB : 0 < B) (hL : 0 < L) (hh : |h| ≤ 1) :
    T L h (cosPart P B σ) = sumG P B L h σ := by
  rw [trace_grid P B L h hs hB]
  apply Finset.sum_congr rfl
  intro k _
  let x := pt P B σ k
  by_cases hd : (pt P B σ k:ℂ) ∈ D L
  · rw [ite_eq_left hd,w_real]
  · have he : 7 < |x| := by
      by_contra! hu
      exact hd ⟨by simpa [x] using hu,by simp; positivity⟩
    have hg : a ≤ |x+h| := by
      have hk := abs_sub_le (x+h) 0 h
      rw [add_sub_cancel_right,sub_zero,zero_sub,abs_neg] at hk
      linarith [a_bounds.2]
    rw [ite_eq_right hd,g_zero hg,Complex.ofReal_zero,zero_mul]

end Shift18.CosGrid
