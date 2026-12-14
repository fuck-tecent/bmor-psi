import Mathlib

open Finset



theorem Conjectures.Goldbach.FixedEvenPostselectedRectangleWeightedOvershoot : (by
  classical
  exact ∀ (I G : Finset ℕ) (P C : ℕ → Finset ℕ) (g : ℕ → ℕ)
    (w e : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (K₁ K M : ℝ),
    0 ≤ K₁ → K₁ ≤ K → 0 ≤ M →
    let m := fun r => ((P r).card : ℝ)
    let F := fun r => ∑ p ∈ P r, a r p
    (∀ r ∈ I, g r ∈ G ∧ 0 < m r ∧ P r ⊆ C (g r) ∧
      0 ≤ w r ∧ (∀ p ∈ C (g r), 0 ≤ a r p) ∧
      K₁*((C (g r)).card : ℝ) ≤ K*m r ∧ F r ≤ M*m r) →
    (∀ t ∈ G, 0 ≤ e t ∧ ∀ E : Finset ℕ, E ⊆ I.filter (fun r => g r = t) →
      (∑ r ∈ E, ∑ p ∈ C t, a r p) ≤ K₁*((C t).card : ℝ)*(E.card : ℝ) + e t) →
    let H := fun r => max 0 (F r-K*m r)
    let B := ∑ t ∈ G, e t
    (∑ r ∈ I, H r) ≤ B ∧
    (∑ r ∈ I, w r * (F r/m r) * H r)^2 ≤ M^3 * B * (∑ r ∈ I, (w r)^2*m r)) := by
  classical
  intro I G P C g w e a K₁ K M hK₁ hK hM m F rows rect H B
  have hK0 := hK₁.trans hK
  have total : (∑ r ∈ I, H r) ≤ B := by
    have maps : ∀ r ∈ I, g r ∈ G := fun r hr => (rows r hr).1
    rw [← sum_fiberwise_of_maps_to maps]
    apply sum_le_sum
    intro t ht
    let U := I.filter (fun r => g r = t)
    let E := U.filter (fun r => K * m r < F r)
    have hE : E ⊆ U := filter_subset _ _
    have hs : (∑ r ∈ U, H r) = ∑ r ∈ E, H r := by
      symm
      apply sum_subset hE
      intro r hr hn
      have hu : F r ≤ K * m r := le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hr,h⟩))
      exact max_eq_left (sub_nonpos.mpr hu)
    rw [hs]
    have hsum : (∑ r ∈ E, (H r + K₁ * ((C t).card : ℝ))) ≤
        ∑ r ∈ E, ∑ p ∈ C t, a r p := by
      apply sum_le_sum
      intro r hr
      obtain ⟨hrU,hrF⟩ := mem_filter.mp hr
      obtain ⟨hrI,hrg⟩ := mem_filter.mp hrU
      obtain ⟨_,_,hp,_,ha,hc,_⟩ := rows r hrI
      rw [hrg] at hp ha hc
      have hle : F r ≤ ∑ p ∈ C t, a r p :=
        sum_le_sum_of_subset_of_nonneg hp (fun p h _ => ha p h)
      change max 0 (F r - K * m r) + _ ≤ _
      rw [max_eq_right (sub_nonneg.mpr hrF.le)]
      linarith only [hc,hle]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
    linarith only [hsum,(rect t ht).2 E hE]
  refine ⟨total, ?_⟩
  have hH : ∀ r, 0 ≤ H r := fun r => le_max_left _ _
  have hW : ∀ r ∈ I, 0 ≤ (w r)^2 * m r :=
    fun r hr => mul_nonneg (sq_nonneg _) (rows r hr).2.1.le
  have hs := sum_sq_le_sum_mul_sum_of_sq_le_mul I
    (r := fun r => w r * (F r / m r) * H r)
    (f := fun r => M^3 * H r)
    (fun r _ => mul_nonneg (pow_nonneg hM _) (hH r)) hW
  refine (hs ?_).trans ?_
  · intro r hr
    obtain ⟨_,hm,hp,_,ha,_,hF⟩ := rows r hr
    have hf : 0 ≤ F r := sum_nonneg (fun p h => ha p (hp h))
    have hq : F r / m r ≤ M := (div_le_iff₀ hm).mpr hF
    have hpow : (F r / m r)^2 ≤ M^2 := pow_le_pow_left₀ (div_nonneg hf hm.le) hq _
    have hle : H r ≤ M * m r := max_le (mul_nonneg hM hm.le)
      ((sub_le_self _ (mul_nonneg hK0 hm.le)).trans hF)
    calc
      _ = (w r)^2 * H r * ((F r/m r)^2 * H r) := by ring
      _ ≤ (w r)^2 * H r * (M^2 * (M * m r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hpow hle (hH r) (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (hH r))
      _ = _ := by ring
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left total (pow_nonneg hM _))
      (sum_nonneg hW)
