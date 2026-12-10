import Mathlib

namespace Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingularSeriesWallisFloorAux

theorem wallis_part (n : ℕ) :
    2 / Real.pi ≤ ∏ k ∈ Finset.range n, (1 - 1 / (2 * (k : ℝ) + 2) ^ 2) := by
  have hW : ∏ k ∈ Finset.range n, (1 - 1 / (2 * (k : ℝ) + 2) ^ 2) = (Real.Wallis.W n)⁻¹ := by
    rw [Real.Wallis.W, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro k _
    have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have h3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
    field_simp
    ring
  rw [hW]
  have h1 := Real.Wallis.W_le n
  have h2 := Real.Wallis.W_pos n
  have h3 : (Real.pi / 2)⁻¹ ≤ (Real.Wallis.W n)⁻¹ := inv_anti₀ h2 h1
  have h4 : (Real.pi / 2)⁻¹ = 2 / Real.pi := inv_div _ _
  rw [h4] at h3
  exact h3

theorem partial_bound (f : ℕ → ℝ)
    (hf1 : ∀ p : ℕ, (p.Prime ∧ 2 < p) → f p = 1 - 1 / ((p : ℝ) - 1) ^ 2)
    (hf2 : ∀ p : ℕ, ¬ (p.Prime ∧ 2 < p) → f p = 1) (n : ℕ) :
    2 / Real.pi ≤ ∏ i ∈ Finset.range n, f i := by
  classical
  have hg0 : ∀ k : ℕ, 0 ≤ 1 - 1 / (2 * (k : ℝ) + 2) ^ 2 := by
    intro k
    have h2 : (1 : ℝ) ≤ (2 * (k : ℝ) + 2) ^ 2 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have h3 : 1 / (2 * (k : ℝ) + 2) ^ 2 ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact h2
    linarith
  have hg1 : ∀ k : ℕ, 1 - 1 / (2 * (k : ℝ) + 2) ^ 2 ≤ 1 := by
    intro k
    have : (0 : ℝ) ≤ 1 / (2 * (k : ℝ) + 2) ^ 2 := by positivity
    linarith
  have hT : ∏ i ∈ (Finset.range n).filter (fun p : ℕ => p.Prime ∧ 2 < p), f i =
      ∏ i ∈ Finset.range n, f i := by
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro x hx hx'
    apply hf2
    intro hP
    exact hx' (Finset.mem_filter.mpr ⟨hx, hP⟩)
  have hodd : ∀ i ∈ (Finset.range n).filter (fun p : ℕ => p.Prime ∧ 2 < p),
      i < n ∧ 3 ≤ i ∧ i % 2 = 1 := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hin, hp, h2⟩ := hi
    refine ⟨hin, h2, ?_⟩
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hval : ∏ i ∈ (Finset.range n).filter (fun p : ℕ => p.Prime ∧ 2 < p), f i =
      ∏ i ∈ (Finset.range n).filter (fun p : ℕ => p.Prime ∧ 2 < p),
        (1 - 1 / (2 * (((i - 3) / 2 : ℕ) : ℝ) + 2) ^ 2) := by
    apply Finset.prod_congr rfl
    intro i hi
    obtain ⟨_, h3, hm⟩ := hodd i hi
    rw [hf1 i (Finset.mem_filter.mp hi).2]
    have hnat : 2 * ((i - 3) / 2) + 3 = i := by omega
    have hcast : 2 * (((i - 3) / 2 : ℕ) : ℝ) + 3 = (i : ℝ) := by exact_mod_cast hnat
    have he : 2 * (((i - 3) / 2 : ℕ) : ℝ) + 2 = (i : ℝ) - 1 := by linarith
    rw [he]
  have himg : ∏ i ∈ (Finset.range n).filter (fun p : ℕ => p.Prime ∧ 2 < p),
        (1 - 1 / (2 * (((i - 3) / 2 : ℕ) : ℝ) + 2) ^ 2) =
      ∏ k ∈ ((Finset.range n).filter (fun p : ℕ => p.Prime ∧ 2 < p)).image
        (fun i : ℕ => (i - 3) / 2), (1 - 1 / (2 * (k : ℝ) + 2) ^ 2) := by
    rw [Finset.prod_image]
    intro i hi j hj hij
    obtain ⟨_, h3, hm⟩ := hodd i hi
    obtain ⟨_, h3', hm'⟩ := hodd j hj
    have hij' : (i - 3) / 2 = (j - 3) / 2 := hij
    omega
  have hsub : ((Finset.range n).filter (fun p : ℕ => p.Prime ∧ 2 < p)).image
      (fun i : ℕ => (i - 3) / 2) ⊆ Finset.range n := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    obtain ⟨hin, h3, hm⟩ := hodd i hi
    rw [Finset.mem_range]
    omega
  have hsplit := Finset.prod_sdiff (f := fun k : ℕ => (1 - 1 / (2 * (k : ℝ) + 2) ^ 2)) hsub
  have hrest : ∏ k ∈ Finset.range n \ ((Finset.range n).filter
      (fun p : ℕ => p.Prime ∧ 2 < p)).image (fun i : ℕ => (i - 3) / 2),
      (1 - 1 / (2 * (k : ℝ) + 2) ^ 2) ≤ 1 := by
    have h := Finset.prod_le_prod₀ (s := Finset.range n \ ((Finset.range n).filter
      (fun p : ℕ => p.Prime ∧ 2 < p)).image (fun i : ℕ => (i - 3) / 2))
      (f := fun k : ℕ => (1 - 1 / (2 * (k : ℝ) + 2) ^ 2)) (g := fun _ => (1 : ℝ))
      (fun k _ => hg0 k) (fun k _ => hg1 k)
    rw [Finset.prod_const_one] at h
    exact h
  have himg0 : 0 ≤ ∏ k ∈ ((Finset.range n).filter (fun p : ℕ => p.Prime ∧ 2 < p)).image
      (fun i : ℕ => (i - 3) / 2), (1 - 1 / (2 * (k : ℝ) + 2) ^ 2) :=
    Finset.prod_nonneg (fun k _ => hg0 k)
  have hw := wallis_part n
  rw [← hT, hval, himg]
  have hmul := mul_le_mul_of_nonneg_right hrest himg0
  rw [one_mul] at hmul
  linarith

theorem tprod_bound (f : ℕ → ℝ)
    (hf1 : ∀ p : ℕ, (p.Prime ∧ 2 < p) → f p = 1 - 1 / ((p : ℝ) - 1) ^ 2)
    (hf2 : ∀ p : ℕ, ¬ (p.Prime ∧ 2 < p) → f p = 1) :
    2 / Real.pi ≤ ∏' p : ℕ, f p := by
  by_cases hm : Multipliable f
  · exact ge_of_tendsto' hm.hasProd.tendsto_prod_nat (fun n => partial_bound f hf1 hf2 n)
  · rw [tprod_eq_one_of_not_multipliable hm, div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]

theorem final_part (C : ℝ) (hC : 2 / Real.pi ≤ C) (s : Finset ℕ) (hs : ∀ p ∈ s, 2 < p) :
    1 / 2 ≤ 2 * C * (∏ p ∈ s, ((p : ℝ) - 1) / ((p : ℝ) - 2)) * (Real.pi / 8) := by
  have hpi := Real.pi_pos
  have hCpi : 2 ≤ C * Real.pi := by
    rw [div_le_iff₀ hpi] at hC
    exact hC
  have hprod : (1 : ℝ) ≤ ∏ p ∈ s, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    have h := Finset.prod_le_prod₀ (s := s) (f := fun _ => (1 : ℝ))
      (g := fun p : ℕ => ((p : ℝ) - 1) / ((p : ℝ) - 2))
      (fun _ _ => zero_le_one) (fun p hp => by
        have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hs p hp
        rw [le_div_iff₀ (by linarith)]
        linarith)
    rw [Finset.prod_const_one] at h
    exact h
  have h5 : 2 * 1 ≤ C * Real.pi * ∏ p ∈ s, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    mul_le_mul hCpi hprod zero_le_one (by linarith)
  nlinarith

end Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingularSeriesWallisFloorAux


theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingularSeriesWallisFloor : (by
  classical
  exact
    let C₀ : ℝ := ∏' p : ℕ,
      if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun N : ℕ => 2*C₀*∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2)
    2/Real.pi ≤ C₀ ∧ ∀ N : ℕ, 2 ≤ N → Even N →
      1/2 ≤ SS N*(Real.pi/8)) := by
  intro C₀ SS
  have hC : 2 / Real.pi ≤ C₀ :=
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingularSeriesWallisFloorAux.tprod_bound _
      (fun p h => if_pos h) (fun p h => if_neg h)
  refine ⟨hC, ?_⟩
  intro N _ _
  exact Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingularSeriesWallisFloorAux.final_part C₀ hC _
    (fun p hp => (Finset.mem_filter.mp hp).2)
