import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchingBoxes

namespace KcNestedSieve

open Finset
open scoped BigOperators Classical

noncomputable section

lemma short_reciprocal_sum (S : Finset ℕ) {q : ℕ} {w : ℝ} (hq : 0 < q) (hw : 0 ≤ w) :
    (∑ p ∈ S.filter (fun p => q < p ∧ (p : ℝ) ≤ q * (1 + w)), 1 / (p : ℝ)) ≤ w := by
  let C := (q : ℝ) * (1 + w)
  let T := S.filter fun p => q < p ∧ (p : ℝ) ≤ C
  have hq' : (q : ℝ) ≤ C := by unfold C; exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  have hqC : q ≤ ⌊C⌋₊ := Nat.le_floor hq'
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hcard : (T.card : ℝ) ≤ q * w := by
    have hsub : T ⊆ Ioc q ⌊C⌋₊ := fun p hp =>
      mem_Ioc.mpr ⟨(mem_filter.mp hp).2.1, Nat.le_floor (mem_filter.mp hp).2.2⟩
    have h := card_le_card hsub
    rw [Nat.card_Ioc] at h
    have hcast : (T.card : ℝ) ≤ ((⌊C⌋₊ - q : ℕ) : ℝ) := Nat.cast_le.mpr h
    rw [Nat.cast_sub hqC] at hcast
    have hceil := Nat.floor_le (hq₀.le.trans hq')
    unfold C at hceil
    linarith only [hcast, hceil]
  change (∑ p ∈ T, 1 / (p : ℝ)) ≤ w
  calc
    _ ≤ ∑ p ∈ T, 1 / (q : ℝ) := by
      exact sum_le_sum fun p hp => one_div_le_one_div_of_le hq₀ (Nat.cast_le.mpr (mem_filter.mp hp).2.1.le)
    _ = (T.card : ℝ) / (q : ℝ) := by simp only [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := (div_le_iff₀ hq₀).mpr (by simpa only [mul_comm] using hcard)

theorem switch_close_bound (X : ℕ) (P : ℕ → Prop)
    (hRec : (∑ p ∈ band (X : ℝ), 1 / (p : ℝ)) ≤ 1) :
    (((switchSource X P).filter (switchClose X)).card : ℝ) ≤ (X : ℝ) * switchWidth X := by
  let B := band (X : ℝ)
  let N (q : ℕ) := B.filter fun p => q < p ∧ (p : ℝ) ≤ q * (1 + switchWidth X)
  let R (p q r : ℕ) := Icc 1 ⌊(X : ℝ) / ((p : ℝ) * q * r)⌋₊
  let S := (switchSource X P).filter (switchClose X)
  let T := B.sigma fun p => B.sigma fun q => (N q).sigma fun r => R p q r
  have hw : 0 ≤ switchWidth X := by
    by_cases h : X = 0
    · simp [h]
    · exact Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 20 * X by omega))) _
  have define (a : ℕ × ℕ) (ha : a ∈ S) :
      ∃ t : Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ, t ∈ T ∧
        t.1 * t.2.1 * t.2.2.1 * t.2.2.2 = a.1 ∧ t.2.2.1 = a.2 := by
    obtain ⟨hS, p, q, k, ht, hg⟩ := mem_filter.mp ha
    have hX := (mem_Icc.mp (mem_product.mp (mem_filter.mp hS).1).1).2
    have hp := (mem_band_prime ht.first).1
    have hq := (mem_band_prime ht.second).1
    have hr := (mem_band_prime ht.third).1
    have hP : (0 : ℝ) < (p : ℝ) * q * a.2 := mul_pos
      (mul_pos (Nat.cast_pos.mpr hp.pos) (Nat.cast_pos.mpr hq.pos)) (Nat.cast_pos.mpr hr.pos)
    have hcard : (k : ℝ) ≤ (X : ℝ) / ((p : ℝ) * q * a.2) := by
      apply (le_div_iff₀ hP).mpr
      rw [mul_comm]
      exact_mod_cast ht.product_eq.trans_le hX
    exact ⟨⟨p,q,a.2,k⟩, mem_sigma.mpr ⟨ht.first, mem_sigma.mpr
      ⟨ht.second, mem_sigma.mpr ⟨mem_filter.mpr ⟨ht.third, ht.second_lt, hg⟩,
        mem_Icc.mpr ⟨ht.cofactor_pos, Nat.le_floor hcard⟩⟩⟩⟩, ht.product_eq, rfl⟩
  let f (a : ℕ × ℕ) := if h : a ∈ S then Classical.choose (define a h) else ⟨0,0,0,0⟩
  have hf (a : ℕ × ℕ) (ha : a ∈ S) : f a ∈ T ∧
      (f a).1 * (f a).2.1 * (f a).2.2.1 * (f a).2.2.2 = a.1 ∧
      (f a).2.2.1 = a.2 := by
    simpa only [f, dif_pos ha] using Classical.choose_spec (define a ha)
  have hs : (S.card : ℝ) ≤ (T.card : ℝ) := by
    exact_mod_cast card_le_card_of_injOn f (fun a ha => (hf a ha).1) (by
      intro a ha a' ha' heq
      have h := (hf a ha).2
      rw [heq] at h
      exact Prod.ext (h.1.symm.trans (hf a' ha').2.1) (h.2.symm.trans (hf a' ha').2.2))
  change (S.card : ℝ) ≤ _
  refine hs.trans ?_
  simp only [T, card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ p ∈ B, ∑ q ∈ B, ∑ r ∈ N q, (X : ℝ) / ((p : ℝ) * q * r) := by
      refine sum_le_sum fun p hp => sum_le_sum fun q hq => sum_le_sum fun r hr => ?_
      have hnn : 0 ≤ (X : ℝ) / ((p : ℝ) * q * r) := by positivity
      simp only [R, Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.floor_le hnn
    _ = (X : ℝ) * ∑ p ∈ B, (1 / (p : ℝ)) * ∑ q ∈ B, (1 / (q : ℝ)) *
        ∑ r ∈ N q, 1 / (r : ℝ) := by
      simp only [mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ (X : ℝ) * ∑ p ∈ B, (1 / (p : ℝ)) * ∑ q ∈ B, (1 / (q : ℝ)) * switchWidth X := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => ?_) (Nat.cast_nonneg _)
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun q hq => ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left (short_reciprocal_sum B (mem_band_prime hq).1.pos hw)
        (by positivity)
    _ = (X : ℝ) * ((∑ p ∈ B, 1 / (p : ℝ)) ^ 2 * switchWidth X) := by
      simp only [← sum_mul, ← mul_sum]
      ring
    _ ≤ _ := by
      have hn : 0 ≤ ∑ p ∈ B, 1 / (p : ℝ) := sum_nonneg fun _ _ => by positivity
      simpa only [one_pow, one_mul] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hRec 2) hw) (Nat.cast_nonneg X)

end
end KcNestedSieve
