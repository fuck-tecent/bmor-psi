import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStar

/- BrickAuxStarOne -/
section

/-! For a single factor small enough to pay directly, put the next
factor either in the first group or in the unused width. -/

open Finset
open scoped Classical
noncomputable section
namespace EXBrick.Star

private theorem fits_single {x : ℝ} (hx : x ≤ 0.1969) : Fits {x} x := by
  intro ν hν hν' y _ hy
  by_cases h : y ≤ ν - 0.00002
  · refine ⟨{y},0,{x},by simp,?_⟩
    simp only [Multiset.sum_singleton, Multiset.sum_zero]
    exact ⟨h,by linarith,by linarith,Or.inl hx⟩
  · refine ⟨0,{y},{x},by simp,?_⟩
    simp only [Multiset.sum_singleton, Multiset.sum_zero]
    exact ⟨by linarith,by linarith,by linarith,Or.inl hx⟩

private theorem small_fee {x : ℝ} (hx : 0.1969 ≤ x) :
    Wang2.Tail.fee x (0.5949 - x - 2*x) ≤ 1.25*x := by
  have hx' : 0 < x := by linarith
  have h : (0.5949 - x - 2*x) / x ≤ 0.0214 :=
    (div_le_iff₀ hx').mpr (by linarith)
  unfold Wang2.Tail.fee
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [h,sq_nonneg (x-0.1969),hx]

theorem one_estimate : Estimate 1 0.0018 := by
  intro P Fs x w F hm hf
  let S := P.filter fun p => 0.1969 ≤ x p ∧ x p ≤ 0.19829
  have hbad (s : Finset ℕ) (hs : s ∈ Fs) :
      ∃ p ∈ S, s = {p} ∧ F s ≤ 1.25 * (w p * x p) := by
    obtain ⟨hc,hsub,_,p,hp,_,h⟩ := hf s hs
    have he : s = {p} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hp) (by simp [hc])).symm
    obtain ⟨_,_,hn,hf'⟩ := h
    have hP := hsub hp
    subst s
    simp only [singleton_val, Multiset.map_singleton, sum_singleton, prod_singleton] at hn hf'
    have hxl : 0.1969 ≤ x p := le_of_not_ge fun hh => hn (fits_single hh)
    refine ⟨p,mem_filter.mpr ⟨hP,hxl,hm.cap p hP⟩,rfl,?_⟩
    exact hf'.trans ((mul_le_mul_of_nonneg_left (small_fee hxl) (hm.nn p hP)).trans_eq (by ring))
  calc
    _ ≤ ∑ s ∈ Fs, 1.25 * ∑ p ∈ s, w p * x p := by
      apply sum_le_sum
      intro s hs
      obtain ⟨p,_,rfl,h⟩ := hbad s hs
      simpa only [sum_singleton] using h
    _ ≤ ∑ s ∈ S.image (fun p => ({p} : Finset ℕ)), 1.25 * ∑ p ∈ s, w p * x p := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro s hs
        obtain ⟨p,hp,rfl,_⟩ := hbad s hs
        exact mem_image.mpr ⟨p,hp,rfl⟩
      · intro s hs _
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
        obtain ⟨hp',hl,_⟩ := mem_filter.mp hp
        rw [sum_singleton]
        exact mul_nonneg (by norm_num) (mul_nonneg (hm.nn p hp') (by linarith))
    _ = 1.25 * ∑ p ∈ S, w p * x p := by
      rw [sum_image (by intro p _ q _ h; simpa using h)]
      simp only [sum_singleton,mul_sum]
    _ ≤ 1.25 * (0.19829 - 0.1969 + 1/10^10) := by
      exact mul_le_mul_of_nonneg_left
        (hm.moment _ _ (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    _ ≤ _ := by norm_num

end EXBrick.Star
end

end
