import Mathlib
open Finset

namespace ShortFrequency
noncomputable def corr (w:ℤ →₀ ℝ) : ℤ →₀ ℝ :=
  ∑ n ∈ w.support, ∑ m ∈ w.support, Finsupp.single (n-m) (w n*w m)
lemma corr_apply (w:ℤ →₀ ℝ) (f:ℤ) : corr w f = ∑ n ∈ w.support,w n*w (n-f) := by
  classical
  simp only [corr,Finsupp.finsetSum_apply]
  apply sum_congr rfl
  intro n _
  rw [sum_eq_single (n-f)]
  · simp
  · intro m _ hm
    apply Finsupp.single_eq_of_ne
    omega
  · intro hm
    simp [Finsupp.notMem_support_iff.mp hm]
lemma corr_nonneg (w:ℤ →₀ ℝ) (hw:∀ n, 0 ≤ w n) (f:ℤ) : 0 ≤ corr w f := by
  rw [corr_apply]
  exact sum_nonneg fun n _ => mul_nonneg (hw n) (hw _)
lemma corr_vanish {H:ℕ} (w:ℤ →₀ ℝ)
    (hw:∀ n m, n ∈ w.support → m ∈ w.support → (n-m).natAbs ≤ H) (f:ℤ) (hf:H < f.natAbs) :
    corr w f = 0 := by
  rw [corr_apply]
  apply sum_eq_zero
  intro n hn
  have hm : n-f ∉ w.support := by
    intro h
    have hh := hw n (n-f) hn h
    simp at hh
    omega
  rw [Finsupp.notMem_support_iff.mp hm,mul_zero]
noncomputable def energy (w:ℤ →₀ ℝ) := ∑ n ∈ w.support,(w n)^2
lemma sqsum_le (w:ℤ →₀ ℝ) (s:Finset ℤ) : (∑ n ∈ s,(w n)^2) ≤ energy w := by
  classical
  calc
    _ = ∑ n ∈ s ∩ w.support,(w n)^2 := by
      symm
      apply sum_subset inter_subset_left
      intro i hi hi'
      have hh : i ∉ w.support := fun hm => hi' (mem_inter.mpr ⟨hi,hm⟩)
      simp [Finsupp.notMem_support_iff.mp hh]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ => sq_nonneg _
lemma corr_le (w:ℤ →₀ ℝ) (f:ℤ) : corr w f ≤ energy w := by
  classical
  have hs := sqsum_le w (w.support.image (fun n=>n-f))
  rw [sum_image (fun i _ j _ hij => by omega)] at hs
  have ha := sum_le_sum (s:=w.support) (fun n _ =>
    (show 2*(w n*w (n-f)) ≤ (w n)^2+(w (n-f))^2 by nlinarith only [sq_nonneg (w n-w (n-f))]))
  rw [←mul_sum,sum_add_distrib] at ha
  rw [corr_apply]
  change _ ≤ ∑ n ∈ w.support,(w n)^2
  unfold energy at hs
  linarith only [ha,hs]
end ShortFrequency