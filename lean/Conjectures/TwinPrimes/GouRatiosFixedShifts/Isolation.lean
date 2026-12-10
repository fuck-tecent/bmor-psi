import Mathlib

namespace GouFixed
open Finset Real

private lemma log_scale_bounds (X n m : ℝ) (hX : 0 < X) (hn : 0 < n) (hm : 0 < m) :
    X * ((m-n)/m) ≤ X * Real.log (m/n) ∧
    X * Real.log (m/n) ≤ X * ((m-n)/n) := by
  have hp := div_pos hm hn
  have hlo := Real.one_sub_inv_le_log_of_pos hp
  have hhi := Real.log_le_sub_one_of_pos hp
  constructor
  · apply mul_le_mul_of_nonneg_left _ hX.le
    convert hlo using 1
    rw [inv_div]
    field_simp
  · apply mul_le_mul_of_nonneg_left _ hX.le
    convert hhi using 1
    field_simp

theorem positive_gap_band {X : ℝ} {h n j : ℕ} (hX : 0 < X) (hn : X ≤ n)
    (hm : ((n+j:ℕ):ℝ) ≤ X * (1+1/(8*((h:ℝ)+1)))) :
    let t := X * Real.log (((n+j:ℕ):ℝ)/n)
    (j<h → t ≤ (h:ℝ)-1) ∧
    (h<j → (h:ℝ)+1/2 ≤ t) ∧
    (j=h → (h:ℝ)-1/8 ≤ t ∧ t ≤ (h:ℝ)) := by
  intro t
  have hn0 : 0 < (n:ℝ) := hX.trans_le hn
  have hm0 : 0 < (n:ℝ)+j := by positivity
  have hh0 : 0 < (h:ℝ)+1 := by positivity
  push_cast at hm
  obtain ⟨hlo,hhi⟩ := log_scale_bounds X (n:ℝ) ((n:ℝ)+j) hX hn0 hm0
  rw [add_sub_cancel_left] at hlo hhi
  have ht : t = X*Real.log (((n:ℝ)+j)/n) := by dsimp [t]; push_cast; rfl
  rw [ht]
  have htop : X*((j:ℝ)/n) ≤ j := by
    rw [← mul_div_assoc, div_le_iff₀ hn0]
    nlinarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg j)]
  have hbottom (c : ℝ) (hc : 0 ≤ c) (hj : c*(1+1/(8*((h:ℝ)+1))) ≤ j) :
      c ≤ X*((j:ℝ)/((n:ℝ)+j)) := by
    rw [← mul_div_assoc, le_div_iff₀ hm0]
    calc c*((n:ℝ)+j) ≤ c*(X*(1+1/(8*((h:ℝ)+1)))) := mul_le_mul_of_nonneg_left hm hc
         _ ≤ X*j := by nlinarith [mul_le_mul_of_nonneg_left hj hX.le]
  refine ⟨fun hlt => (hhi.trans htop).trans (by exact_mod_cast (show (j:ℤ) ≤ (h:ℤ)-1 by omega)), ?_, ?_⟩
  · intro hlt
    refine (hbottom ((h:ℝ)+1/2) (by positivity) ?_).trans hlo
    have hj : (h:ℝ)+1 ≤ j := by exact_mod_cast (show h+1≤j by omega)
    apply le_trans _ hj
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) h]
  · intro hjh
    subst j
    refine ⟨?_, hhi.trans htop⟩
    by_cases hh : 1 ≤ h
    · have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
      refine (hbottom ((h:ℝ)-1/8) (by linarith) ?_).trans hlo
      field_simp
      linarith
    · have hz : h=0 := by omega
      subst h
      simp [hn0.ne']

theorem isolate_finite_sum {X : ℝ} {h : ℕ} (hX : 0 < X) (s : Finset ℕ)
    (hs : ∀ n ∈ s, X ≤ (n:ℝ) ∧ (n:ℝ) ≤ X*(1+1/(8*((h:ℝ)+1))))
    (w : ℕ → ℝ) (φ : ℝ → ℝ)
    (hsupp : ∀ t, t ≤ (h:ℝ)-1/2 ∨ (h:ℝ)+1/2 ≤ t → φ t=0) :
    (∑ n ∈ s, ∑ m ∈ s with n < m, w n*w m*φ (X*Real.log ((m:ℝ)/n))) =
      ∑ n ∈ s, if 0<h ∧ n+h∈s then w n*w (n+h)*φ (X*Real.log (((n+h:ℕ):ℝ)/n)) else 0 := by
  apply sum_congr rfl
  intro n hn
  have hoff (m : ℕ) (hm : m ∈ s.filter (n < ·)) (hne : m ≠ n+h) :
      w n*w m*φ (X*Real.log ((m:ℝ)/n))=0 := by
    obtain ⟨hms,hnm⟩ := mem_filter.mp hm
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hnm.le
    have H := positive_gap_band (h:=h) hX (hs n hn).1 (hs _ hms).2
    rw [hsupp _ (by
      rcases lt_or_gt_of_ne (show j≠h by omega) with hj | hj
      · exact .inl (by linarith [H.1 hj])
      · exact .inr (H.2.1 hj)), mul_zero]
  split_ifs with hp
  · apply sum_eq_single
    · exact hoff
    · intro hnot
      exact (hnot (mem_filter.mpr ⟨hp.2, by omega⟩)).elim
  · apply sum_eq_zero
    intro m hm
    refine hoff m hm ?_
    rintro rfl
    obtain ⟨hms,hnm⟩ := mem_filter.mp hm
    exact hp ⟨by omega, hms⟩

end GouFixed
