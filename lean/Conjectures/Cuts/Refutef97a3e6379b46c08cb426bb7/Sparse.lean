import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.Defs

/-! Squarefree moduli with arbitrarily small unit density and no prime factor at most 100. -/

noncomputable section
namespace PreGcd
open Finset

theorem density_pos {W : ℕ} (hw : Suitable W) : 0 < density W :=
  div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hw.1)) (Nat.cast_pos.mpr hw.1)

theorem density_le_one {W : ℕ} (hw : Suitable W) : density W ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.totient_le W)) (Nat.cast_pos.mpr hw.1).le

private lemma large_prime_sum (B : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ 100 < p) ∧ B < ∑ p ∈ s, (p:ℝ)⁻¹ := by
  by_contra! h
  apply not_summable_one_div_on_primes
  apply (summable_nat_add_iff 101).mp
  refine summable_of_sum_range_le (c := B) (fun n => Set.indicator_nonneg
    (fun i _ => by positivity) _) ?_
  intro n
  let s := (range n).image fun k => k + 101
  have hP (p : ℕ) (hp : p ∈ s.filter Nat.Prime) : p.Prime ∧ 100 < p := by
    obtain ⟨hmem,hpr⟩ := mem_filter.mp hp
    obtain ⟨k,_,rfl⟩ := mem_image.mp hmem
    exact ⟨hpr, by omega⟩
  have hb := h _ hP
  rw [sum_filter, sum_image (by intro i _ j _ hij; simp only [Nat.add_right_cancel_iff] at hij; exact hij)] at hb
  simpa [Set.indicator, one_div] using hb

theorem density_small {ε : ℝ} (he : 0 < ε) : ∃ W : ℕ, Suitable W ∧ density W ≤ ε := by
  obtain ⟨s,hs,hB⟩ := large_prime_sum (-Real.log ε)
  let W := ∏ p ∈ s, p
  have hfac : W.primeFactors = s := Nat.primeFactors_prod (fun p hp => (hs p hp).1)
  have hw : 0 < W := prod_pos (fun p hp => (hs p hp).1.pos)
  have hsq := Nat.squarefree_prod_primeFactors W
  rw [hfac] at hsq
  refine ⟨W, ⟨hw,hsq,fun p hp => (hs p (hfac ▸ hp)).2⟩, ?_⟩
  have heq := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors W)
  push_cast at heq
  rw [density, heq, hfac, mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hw.ne')]
  calc
    _ ≤ ∏ p ∈ s, Real.exp (-(p:ℝ)⁻¹) := by
      apply prod_le_prod₀
      · exact fun p hp => sub_nonneg.mpr
          (inv_le_one_of_one_le₀ (by exact_mod_cast (hs p hp).1.pos))
      · exact fun p _ => by simpa [sub_eq_neg_add] using Real.add_one_le_exp (-(p:ℝ)⁻¹)
    _ ≤ ε := by
      rw [← Real.exp_sum, sum_neg_distrib, ← Real.le_log_iff_exp_le he]
      linarith

end PreGcd
