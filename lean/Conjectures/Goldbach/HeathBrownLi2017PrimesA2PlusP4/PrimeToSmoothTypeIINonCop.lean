import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.BasicSetup
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.TypeIEstimate
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.LatticeMultiplicity
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.JacobiBilinearCancellation
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughPairsEquidistribution
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFourthMoment
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.BoxPiecewiseRough
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.PrimeToSmoothTypeIICore
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.PrimeToSmoothTypeIIBoundary
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.PrimeToSmoothTypeIIL2

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

section ElementaryDivisorSums

/-- Tail sum bound `sum_{k in Icc A N} 1 / k^2 <= 2 / A` for `1 <= A`. -/
lemma sum_inv_sq_Icc_from_le {A N : ℕ} (hA : 1 ≤ A) :
    ∑ k ∈ Finset.Icc A N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 / (A : ℝ) := by
  have hge2 : ∀ {B M : ℕ}, 2 ≤ B →
      ∑ k ∈ Finset.Icc B M, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 / (B : ℝ) := by
    intro B M hB2
    by_cases hBM : M < B
    · have hemp : Finset.Icc B M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      positivity
    · have hle : ∀ k ∈ Finset.Icc B M,
          (1 : ℝ) / ((k : ℝ) ^ 2) ≤ (1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ) := by
        intro k hk
        have hkI := Finset.mem_Icc.mp hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        rw [hcast]
        rw [div_sub_div _ _ (by linarith) (by linarith)]
        rw [div_le_div_iff₀ (sq_pos_of_pos hk_pos) (mul_pos (by linarith) hk_pos)]
        nlinarith
      have htel : (∑ k ∈ Finset.Icc B M, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ))) =
          (1 : ℝ) / ((B - 1 : ℕ) : ℝ) - (1 : ℝ) / (M : ℝ) := by
        have hlen : M = B + (M - B) := by omega
        set d := M - B
        have hrec : ∀ m : ℕ,
            (∑ k ∈ Finset.Icc B (B + m), ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ))) =
            (1 : ℝ) / ((B - 1 : ℕ) : ℝ) - (1 : ℝ) / ((B + m : ℕ) : ℝ) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            have hsucc : Finset.Icc B (B + (m + 1)) = insert (B + (m + 1)) (Finset.Icc B (B + m)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnotmem : B + (m + 1) ∉ Finset.Icc B (B + m) := by
              simp only [Finset.mem_Icc]; omega
            rw [hsucc, Finset.sum_insert hnotmem, ih]
            have hsub : B + (m + 1) - 1 = B + m := by omega
            rw [hsub]; ring
        have hres := hrec d
        rw [← hlen] at hres
        exact hres
      have h1 := (Finset.sum_le_sum hle).trans_eq htel
      have h2 : (1 : ℝ) / ((B - 1 : ℕ) : ℝ) - (1 : ℝ) / (M : ℝ) ≤ (1 : ℝ) / ((B - 1 : ℕ) : ℝ) := by
        have : (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ) := by positivity
        linarith
      have h3 : (1 : ℝ) / ((B - 1 : ℕ) : ℝ) ≤ 2 / (B : ℝ) := by
        have hBm1_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B - 1)
        have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
        rw [div_le_div_iff₀ hBm1_pos hB_pos]
        have hcast : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
        have hB2r : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
        linarith
      linarith
  by_cases hA1 : A = 1
  · subst hA1
    by_cases hN0 : N = 0
    · subst hN0; simp
    · have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : 1 ∉ Finset.Icc 2 N := by simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem]
      have h2 := hge2 (B := 2) (M := N) (by omega)
      norm_num at h2 ⊢
      linarith
  · exact hge2 (by omega)

/-- Elementary bound `sum_{g in Icc z0 N} tau(g) / g^2 <= 8 / sqrt(z0)` for `1 <= z0`. -/
lemma sum_divisors_div_sq_from_le {z₀ N : ℕ} (hz₀ : 1 ≤ z₀) :
    ∑ g ∈ Finset.Icc z₀ N, ((Nat.divisors g).card : ℝ) / ((g : ℝ) ^ 2) ≤
      8 / (Nat.sqrt z₀ : ℝ) := by
  set s := Nat.sqrt z₀
  have hs : 1 ≤ s := by
    have : 1 ≤ Nat.sqrt z₀ := Nat.sqrt_pos.mpr (by omega)
    exact this
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  -- Express sum as sum over pairs (d, k) in Icc 1 N x Icc 1 N with z0 <= d * k <= N
  have hrew : (∑ g ∈ Finset.Icc z₀ N, ((Nat.divisors g).card : ℝ) / ((g : ℝ) ^ 2)) =
      ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => z₀ ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ N),
        (1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2)) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => z₀ ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ N))
      (t := Finset.Icc z₀ N)
      (g := fun p => p.1 * p.2)
      (fun p hp => by
        have h := (Finset.mem_filter.mp hp).2
        exact Finset.mem_Icc.mpr h)
      (fun p => (1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2)))
    rw [← hfib]
    apply Finset.sum_congr rfl; intro g hg
    have hgI := Finset.mem_Icc.mp hg
    have hconst : ∀ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
          (fun p => z₀ ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ N)).filter (fun p => p.1 * p.2 = g),
        (1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2)) = (1 : ℝ) / ((g : ℝ) ^ 2) := by
      intro p hp
      have hmul : p.1 * p.2 = g := (Finset.mem_filter.mp hp).2
      have hmul_r : (p.1 : ℝ) * (p.2 : ℝ) = (g : ℝ) := by exact_mod_cast hmul
      rw [← mul_pow, hmul_r]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    congr 1
    -- Bijection between fiber and Nat.divisors g
    have hcard : (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
          (fun p => z₀ ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ N)).filter (fun p => p.1 * p.2 = g)).card =
        (Nat.divisors g).card := by
      apply Finset.card_bij (fun p _ => p.1)
      · intro p hp
        have h1 := (Finset.mem_filter.mp hp).2
        exact Nat.mem_divisors.mpr ⟨⟨p.2, h1.symm⟩, by omega⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        have hp1_pos : 0 < p₁.1 := by
          have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).1).1
          omega
        have heq2 : p₁.2 = p₂.2 := by
          have : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by rw [← heq] at h2; rw [h1, ← h2]
          exact Nat.eq_of_mul_eq_mul_left hp1_pos this
        exact Prod.ext heq heq2
      · intro d hd
        have hd' := Nat.mem_divisors.mp hd
        rcases hd'.1 with ⟨k, hk⟩
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd'.1 (by omega)
        have hd_le : d ≤ g := Nat.le_of_dvd (by omega) hd'.1
        have hk_pos : 0 < k := by
          by_contra h0; have : k = 0 := by omega
          subst this; simp at hk; omega
        have hk_le : k ≤ g := by
          have : k ∣ g := ⟨d, by rw [hk, mul_comm]⟩
          exact Nat.le_of_dvd (by omega) this
        refine ⟨(d, k), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, by omega⟩, hk.symm⟩
    exact_mod_cast hcard.symm
  rw [hrew]
  -- Every pair with d * k >= z0 has d >= s or k >= s (since (s - 1) * (s - 1) < z0)
  have hsub : (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => z₀ ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ N) ⊆
      (Finset.Icc s N ×ˢ Finset.Icc 1 N) ∪ (Finset.Icc 1 N ×ˢ Finset.Icc s N) := by
    intro p hp
    have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have h2 := (Finset.mem_filter.mp hp).2
    have hge : s ≤ p.1 ∨ s ≤ p.2 := by
      by_contra hlt
      push Not at hlt
      have h1lt : p.1 * p.2 < s * s := Nat.mul_lt_mul'' hlt.1 hlt.2
      have hsq : s * s ≤ z₀ := Nat.sqrt_le z₀
      omega
    rcases hge with hge1 | hge2
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hge1, (Finset.mem_Icc.mp h1.1).2⟩, h1.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨h1.1, Finset.mem_Icc.mpr ⟨hge2, (Finset.mem_Icc.mp h1.2).2⟩⟩)
  have hle1 : (∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => z₀ ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ N),
        (1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2))) ≤
      ∑ p ∈ (Finset.Icc s N ×ˢ Finset.Icc 1 N) ∪ (Finset.Icc 1 N ×ˢ Finset.Icc s N),
        (1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hle2 : (∑ p ∈ (Finset.Icc s N ×ˢ Finset.Icc 1 N) ∪ (Finset.Icc 1 N ×ˢ Finset.Icc s N),
        (1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2))) ≤
      (∑ p ∈ Finset.Icc s N ×ˢ Finset.Icc 1 N, (1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2))) +
      (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc s N, (1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2))) := by
    have hu := Finset.sum_union_inter (s₁ := Finset.Icc s N ×ˢ Finset.Icc 1 N)
      (s₂ := Finset.Icc 1 N ×ˢ Finset.Icc s N)
      (f := fun p : ℕ × ℕ => (1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2)))
    have hnn : (0 : ℝ) ≤ ∑ p ∈ (Finset.Icc s N ×ˢ Finset.Icc 1 N) ∩ (Finset.Icc 1 N ×ˢ Finset.Icc s N),
        (1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2)) := Finset.sum_nonneg (fun _ _ => by positivity)
    linarith
  have hpart1 : (∑ p ∈ Finset.Icc s N ×ˢ Finset.Icc 1 N,
      (1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2))) ≤ 4 / (s : ℝ) := by
    rw [Finset.sum_product]
    have hfac : (∑ d ∈ Finset.Icc s N, ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (((d : ℝ) ^ 2) * ((k : ℝ) ^ 2))) =
        (∑ d ∈ Finset.Icc s N, (1 : ℝ) / ((d : ℝ) ^ 2)) *
        (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      ring
    rw [hfac]
    have ha := sum_inv_sq_Icc_from_le (A := s) (N := N) hs
    have hb : (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 2 := by
      simpa using sum_inv_sq_Icc_from_le (A := 1) (N := N) (by omega)
    have hmul := mul_le_mul ha hb (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    calc (∑ d ∈ Finset.Icc s N, (1 : ℝ) / ((d : ℝ) ^ 2)) *
          (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2))
        ≤ (2 / (s : ℝ)) * 2 := hmul
      _ = 4 / (s : ℝ) := by ring
  have hpart2 : (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc s N,
      (1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2))) ≤ 4 / (s : ℝ) := by
    rw [Finset.sum_product]
    have hfac : (∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc s N, (1 : ℝ) / (((d : ℝ) ^ 2) * ((k : ℝ) ^ 2))) =
        (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / ((d : ℝ) ^ 2)) *
        (∑ k ∈ Finset.Icc s N, (1 : ℝ) / ((k : ℝ) ^ 2)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      ring
    rw [hfac]
    have ha : (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / ((d : ℝ) ^ 2)) ≤ 2 := by
      simpa using sum_inv_sq_Icc_from_le (A := 1) (N := N) (by omega)
    have hb := sum_inv_sq_Icc_from_le (A := s) (N := N) hs
    have hmul := mul_le_mul ha hb (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    calc (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / ((d : ℝ) ^ 2)) *
          (∑ k ∈ Finset.Icc s N, (1 : ℝ) / ((k : ℝ) ^ 2))
        ≤ 2 * (2 / (s : ℝ)) := hmul
      _ = 4 / (s : ℝ) := by ring
  calc (∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => z₀ ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ N),
          (1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2)))
      ≤ (∑ p ∈ (Finset.Icc s N ×ˢ Finset.Icc 1 N) ∪ (Finset.Icc 1 N ×ˢ Finset.Icc s N),
          (1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2))) := hle1
    _ ≤ (∑ p ∈ Finset.Icc s N ×ˢ Finset.Icc 1 N, (1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2))) +
        (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc s N, (1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2))) := hle2
    _ ≤ 4 / (s : ℝ) + 4 / (s : ℝ) := add_le_add hpart1 hpart2
    _ = 8 / (s : ℝ) := by ring

/-- Elementary bound `sum_{g in Icc 1 N} tau(g) / g <= (log N + 1)^2` for `1 <= N`. -/
lemma sum_divisors_div_self_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ g ∈ Finset.Icc 1 N, ((Nat.divisors g).card : ℝ) / (g : ℝ) ≤
      (Real.log (N : ℝ) + 1) ^ 2 := by
  have h1 : (∑ g ∈ Finset.Icc 1 N, ((Nat.divisors g).card : ℝ) / (g : ℝ)) =
      ∑ g ∈ Finset.Icc 1 N, ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d ∣ g), (1 : ℝ) / (g : ℝ) := by
    apply Finset.sum_congr rfl; intro g hg
    have hgI := Finset.mem_Icc.mp hg
    have hd_eq : (Finset.Icc 1 N).filter (fun d => d ∣ g) = Nat.divisors g := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hdg⟩; exact ⟨hdg, by omega⟩
      · rintro ⟨hdg, _⟩
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdg (by omega)
        have hd_le : d ≤ g := Nat.le_of_dvd (by omega) hdg
        exact ⟨⟨by omega, by omega⟩, hdg⟩
    rw [hd_eq, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [h1]
  have hswap : (∑ g ∈ Finset.Icc 1 N, ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d ∣ g), (1 : ℝ) / (g : ℝ)) =
      ∑ d ∈ Finset.Icc 1 N, ∑ g ∈ (Finset.Icc 1 N).filter (fun g => d ∣ g), (1 : ℝ) / (g : ℝ) := by
    simp_rw [Finset.sum_filter]; exact Finset.sum_comm
  rw [hswap]
  have hper_d : ∀ d ∈ Finset.Icc 1 N,
      (∑ g ∈ (Finset.Icc 1 N).filter (fun g => d ∣ g), (1 : ℝ) / (g : ℝ)) ≤
        ((1 : ℝ) / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := by
    intro d hd
    have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
    have hbij : (∑ g ∈ (Finset.Icc 1 N).filter (fun g => d ∣ g), (1 : ℝ) / (g : ℝ)) =
        ((1 : ℝ) / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 (N / d), (1 : ℝ) / (m : ℝ) := by
      rw [Finset.mul_sum]; symm
      apply Finset.sum_bij (fun m _ => d * m)
      · intro m hm
        have hmI := Finset.mem_Icc.mp hm
        have hdm : d * m ≤ N := by have := (Nat.le_div_iff_mul_le hd_pos).mp hmI.2; linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hdm⟩, dvd_mul_right d m⟩
      · intro m₁ _ m₂ _ h; exact Nat.eq_of_mul_eq_mul_left hd_pos h
      · intro g hg
        have hg' := Finset.mem_filter.mp hg
        have hgI := Finset.mem_Icc.mp hg'.1
        rcases hg'.2 with ⟨m, rfl⟩
        refine ⟨m, Finset.mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)⟩, rfl⟩
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hgI; omega
      · intro m _; push_cast; rw [one_div_mul_one_div]
    rw [hbij]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self N d))
      (fun _ _ _ => by positivity)
  have hsum_le : (∑ d ∈ Finset.Icc 1 N, ∑ g ∈ (Finset.Icc 1 N).filter (fun g => d ∣ g), (1 : ℝ) / (g : ℝ)) ≤
      (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) ^ 2 := by
    calc (∑ d ∈ Finset.Icc 1 N, ∑ g ∈ (Finset.Icc 1 N).filter (fun g => d ∣ g), (1 : ℝ) / (g : ℝ))
        ≤ ∑ d ∈ Finset.Icc 1 N, ((1 : ℝ) / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum hper_d
      _ = (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) ^ 2 := by rw [← Finset.sum_mul, sq]
  have hlog := harmonic_sum_le_log_add_one (D := N) hN
  exact hsum_le.trans (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hlog 2)

/-- Elementary bound `sum_{g in Icc 1 N} tau(g) <= N * (log N + 1)` for `1 <= N`. -/
lemma sum_divisors_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ g ∈ Finset.Icc 1 N, ((Nat.divisors g).card : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ) + 1) := by
  have h1 : (∑ g ∈ Finset.Icc 1 N, ((Nat.divisors g).card : ℝ)) =
      ∑ g ∈ Finset.Icc 1 N, ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d ∣ g), (1 : ℝ) := by
    apply Finset.sum_congr rfl; intro g hg
    have hgI := Finset.mem_Icc.mp hg
    have hd_eq : (Finset.Icc 1 N).filter (fun d => d ∣ g) = Nat.divisors g := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hdg⟩; exact ⟨hdg, by omega⟩
      · rintro ⟨hdg, _⟩
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdg (by omega)
        have hd_le : d ≤ g := Nat.le_of_dvd (by omega) hdg
        exact ⟨⟨by omega, by omega⟩, hdg⟩
    rw [hd_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1]
  have hswap : (∑ g ∈ Finset.Icc 1 N, ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d ∣ g), (1 : ℝ)) =
      ∑ d ∈ Finset.Icc 1 N, ∑ g ∈ (Finset.Icc 1 N).filter (fun g => d ∣ g), (1 : ℝ) := by
    simp_rw [Finset.sum_filter]; exact Finset.sum_comm
  rw [hswap]
  have hper_d : ∀ d ∈ Finset.Icc 1 N,
      (∑ g ∈ (Finset.Icc 1 N).filter (fun g => d ∣ g), (1 : ℝ)) ≤ (N : ℝ) / (d : ℝ) := by
    intro d hd
    have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
    have hcard : ((Finset.Icc 1 N).filter (fun g => d ∣ g)).card = N / d := by
      have hcard_icc : (Finset.Icc 1 (N / d)).card = N / d := by simp [Nat.card_Icc]
      rw [← hcard_icc]
      symm
      apply Finset.card_bij (fun m _ => d * m)
      · intro m hm
        have hmI := Finset.mem_Icc.mp hm
        have hdm : d * m ≤ N := by have := (Nat.le_div_iff_mul_le hd_pos).mp hmI.2; linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hdm⟩, dvd_mul_right d m⟩
      · intro m₁ _ m₂ _ h; exact Nat.eq_of_mul_eq_mul_left hd_pos h
      · intro g hg
        have hg' := Finset.mem_filter.mp hg
        have hgI := Finset.mem_Icc.mp hg'.1
        rcases hg'.2 with ⟨m, rfl⟩
        refine ⟨m, Finset.mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)⟩, rfl⟩
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hgI; omega
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    rw [le_div_iff₀ hd_r]
    exact_mod_cast Nat.div_mul_le_self N d
  calc (∑ d ∈ Finset.Icc 1 N, ∑ g ∈ (Finset.Icc 1 N).filter (fun g => d ∣ g), (1 : ℝ))
      ≤ ∑ d ∈ Finset.Icc 1 N, (N : ℝ) / (d : ℝ) := Finset.sum_le_sum hper_d
    _ = (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
    _ ≤ (N : ℝ) * (Real.log (N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le_log_add_one (D := N) hN) (Nat.cast_nonneg _)

end ElementaryDivisorSums

section NonCoprimeReduction

/-- Count of pairs `(b1, b2) in boxRoughs X z0 x boxRoughs X z0` with `not Coprime b1 (2*q)`
    and `(2*q) | (b2^2 - lam2 * b1^2)`. -/
noncomputable def boxNonCopCongCount (X z₀ q lam₂ : ℕ) : ℕ := by
  letI := Classical.propDecidable
  exact ((boxRoughs X z₀ ×ˢ boxRoughs X z₀).filter
    (fun bb => ¬ Nat.Coprime bb.1 (2 * q) ∧
      ((2 * q : ℕ) : ℤ) ∣ ((bb.2 : ℤ) ^ 2 - (lam₂ : ℤ) * (bb.1 : ℤ) ^ 2))).card

lemma boxNonCopCongCount_eq_sum (X z₀ q lam₂ : ℕ) :
    (boxNonCopCongCount X z₀ q lam₂ : ℝ) =
      ∑ b₁ ∈ boxRoughs X z₀, ∑ b₂ ∈ boxRoughs X z₀,
        if ¬ Nat.Coprime b₁ (2 * q) ∧
            ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) then
          (1 : ℝ)
        else 0 := by
  classical
  unfold boxNonCopCongCount
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
  apply Finset.sum_congr rfl; intro b₁ _
  apply Finset.sum_congr rfl; intro b₂ _
  split_ifs <;> simp

/-- Every element of `boxRoughs X z0` (for `z0 >= 3`) is odd. -/
lemma odd_of_mem_boxRoughs {X z₀ b : ℕ} (hz₀ : 3 ≤ z₀) (hb : b ∈ boxRoughs X z₀) :
    Odd b := by
  classical
  unfold boxRoughs at hb
  have h := (Finset.mem_filter.mp hb).2
  have hndvd : ¬ (2 ∣ b) := h 2 Nat.prime_two (by omega)
  exact Nat.odd_iff.mpr (by omega)

/-- For `g0 = gcd(q, gcd(b1, b2))` of a non-coprime congruence pair `(b1, b2)` with `Coprime lam2 q`,
    we have `z0 <= g0 <= boxP2 X` and `g0 | q`, and letting `q1 = q / g0`, `d = gcd(q1, g0)`,
    `m = q1 / d`, the quotients `c1 = b1 / g0`, `c2 = b2 / g0` lie in `roughInterval L R z0`,
    are coprime to `m`, and satisfy `m | (c2^2 - lam2 * c1^2)`. -/
lemma noncop_pair_factor_props {X z₀ q lam₂ b₁ b₂ : ℕ}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hq : 1 ≤ q) (hcop_lam : Nat.Coprime lam₂ q)
    (hb₁ : b₁ ∈ boxRoughs X z₀) (hb₂ : b₂ ∈ boxRoughs X z₀)
    (hnc : ¬ Nat.Coprime b₁ (2 * q))
    (hcong : ((2 * q : ℕ) : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2)) :
    let g₀ := Nat.gcd q (Nat.gcd b₁ b₂)
    let q₁ := q / g₀
    let d := Nat.gcd q₁ g₀
    let m := q₁ / d
    let c₁ := b₁ / g₀
    let c₂ := b₂ / g₀
    z₀ ≤ g₀ ∧ g₀ ≤ boxP2 X ∧ g₀ ∣ q ∧ g₀ ∣ b₁ ∧ g₀ ∣ b₂ ∧
      d ∈ Nat.divisors g₀ ∧ g₀ * d * m = q ∧ 1 ≤ m ∧
      c₁ ∈ roughInterval ((boxP1 X - 1) / g₀) (boxP2 X / g₀) z₀ ∧
      c₂ ∈ roughInterval ((boxP1 X - 1) / g₀) (boxP2 X / g₀) z₀ ∧
      Nat.Coprime c₁ m ∧ Nat.Coprime c₂ m ∧
      (m : ℤ) ∣ ((c₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (c₁ : ℤ) ^ 2) := by
  classical
  dsimp only
  set g₀ := Nat.gcd q (Nat.gcd b₁ b₂)
  set q₁ := q / g₀
  set d := Nat.gcd q₁ g₀
  set m := q₁ / d
  set c₁ := b₁ / g₀
  set c₂ := b₂ / g₀
  have hodd₁ := odd_of_mem_boxRoughs hz₀ hb₁
  have hb₁_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hb₁).1
  have hb₂_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hb₂).1
  have hP1_pos : 1 ≤ boxP1 X := by have := (box_params_ge hX).1; omega
  have hb₁_pos : 0 < b₁ := by omega
  have hb₂_pos : 0 < b₂ := by omega
  have hcop2 : Nat.Coprime b₁ 2 := Nat.coprime_two_right.mpr hodd₁
  have hnc_q : ¬ Nat.Coprime b₁ q := fun hc => hnc (hcop2.mul_right hc)
  -- Find a prime p dividing both b1 and q
  have hex_p : ∃ p, Nat.Prime p ∧ p ∣ b₁ ∧ p ∣ q := by
    have hne : Nat.gcd b₁ q ≠ 1 := hnc_q
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    exact ⟨p, hp, dvd_trans hpd (Nat.gcd_dvd_left _ _), dvd_trans hpd (Nat.gcd_dvd_right _ _)⟩
  rcases hex_p with ⟨p, hp, hpb₁, hpq⟩
  have hp_ge_z0 : z₀ ≤ p := by
    by_contra hlt
    exact (Finset.mem_filter.mp hb₁).2 p hp (by omega) hpb₁
  have hq_dvd : (q : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) :=
    dvd_trans (by exact_mod_cast (dvd_mul_left q 2)) hcong
  have hpb₂ : p ∣ b₂ := by
    have hpz : (p : ℤ) ∣ ((b₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (b₁ : ℤ) ^ 2) :=
      dvd_trans (by exact_mod_cast hpq) hq_dvd
    have hpb1z : (p : ℤ) ∣ ((lam₂ : ℤ) * (b₁ : ℤ) ^ 2) :=
      dvd_mul_of_dvd_right (dvd_pow (by exact_mod_cast hpb₁) (by norm_num)) _
    have hpb2sqz : (p : ℤ) ∣ (b₂ : ℤ) ^ 2 := by
      have := dvd_add hpz hpb1z
      convert this using 1; ring
    have hpb2sq : p ∣ b₂ ^ 2 := by exact_mod_cast hpb2sqz
    exact hp.dvd_of_dvd_pow hpb2sq
  have hpg₀ : p ∣ g₀ := Nat.dvd_gcd hpq (Nat.dvd_gcd hpb₁ hpb₂)
  have hg₀_dvd_q : g₀ ∣ q := Nat.gcd_dvd_left _ _
  have hg₀_dvd_b₁ : g₀ ∣ b₁ := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hg₀_dvd_b₂ : g₀ ∣ b₂ := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hg₀_pos : 0 < g₀ := Nat.pos_of_dvd_of_pos hg₀_dvd_q (by omega)
  have hg₀_ge_z0 : z₀ ≤ g₀ := hp_ge_z0.trans (Nat.le_of_dvd hg₀_pos hpg₀)
  have hg₀_le_P2 : g₀ ≤ boxP2 X := (Nat.le_of_dvd hb₁_pos hg₀_dvd_b₁).trans hb₁_mem.2
  have hq_eq : g₀ * q₁ = q := Nat.mul_div_cancel' hg₀_dvd_q
  have hq₁_pos : 0 < q₁ :=
    Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hq_eq; omega)
  have hd_dvd_q₁ : d ∣ q₁ := Nat.gcd_dvd_left _ _
  have hd_dvd_g₀ : d ∣ g₀ := Nat.gcd_dvd_right _ _
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_g₀ hg₀_pos
  have hd_mem : d ∈ Nat.divisors g₀ := Nat.mem_divisors.mpr ⟨hd_dvd_g₀, by omega⟩
  have hq₁_eq : d * m = q₁ := Nat.mul_div_cancel' hd_dvd_q₁
  have hgdm : g₀ * d * m = q := by rw [mul_assoc, hq₁_eq, hq_eq]
  have hm_pos : 1 ≤ m :=
    Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hq₁_eq; omega)
  -- Show c1, c2 in roughInterval ((boxP1 X - 1) / g0) (boxP2 X / g0) z0
  have hc_mem : ∀ b ∈ boxRoughs X z₀, g₀ ∣ b →
      b / g₀ ∈ roughInterval ((boxP1 X - 1) / g₀) (boxP2 X / g₀) z₀ := by
    intro b hb hgb
    have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    have hmul : g₀ * (b / g₀) = b := Nat.mul_div_cancel' hgb
    rw [mem_roughInterval_iff]
    refine ⟨?_, ?_, ?_⟩
    · have hlt : (boxP1 X - 1) / g₀ * g₀ ≤ boxP1 X - 1 := Nat.div_mul_le_self _ _
      by_contra hle
      have hdivle : b / g₀ ≤ (boxP1 X - 1) / g₀ := by omega
      have hmulle : g₀ * (b / g₀) ≤ g₀ * ((boxP1 X - 1) / g₀) := Nat.mul_le_mul_left g₀ hdivle
      have hle2 : b ≤ boxP1 X - 1 := by nlinarith
      omega
    · exact (Nat.le_div_iff_mul_le hg₀_pos).mpr (by linarith [hbI.2])
    · intro r hr hrlt hrd
      exact (Finset.mem_filter.mp hb).2 r hr hrlt (dvd_trans hrd (Nat.div_dvd_of_dvd hgb))
  have hc₁_mem := hc_mem b₁ hb₁ hg₀_dvd_b₁
  have hc₂_mem := hc_mem b₂ hb₂ hg₀_dvd_b₂
  -- Show m | (c2^2 - lam2 * c1^2)
  have hb₁_eq : g₀ * c₁ = b₁ := Nat.mul_div_cancel' hg₀_dvd_b₁
  have hb₂_eq : g₀ * c₂ = b₂ := Nat.mul_div_cancel' hg₀_dvd_b₂
  have hm_dvd_diff : (m : ℤ) ∣ ((c₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (c₁ : ℤ) ^ 2) := by
    set g' := g₀ / d
    have hg₀_eq : d * g' = g₀ := Nat.mul_div_cancel' hd_dvd_g₀
    have hcop_mg' : Nat.Coprime m g' := by
      have := Nat.coprime_div_gcd_div_gcd hd_pos
      simpa only [m, g', d] using this
    have hq_div_g0sq : (g₀ * q₁ : ℤ) ∣ ((g₀ : ℤ) ^ 2 * ((c₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (c₁ : ℤ) ^ 2)) := by
      have h1 : (g₀ * q₁ : ℤ) = (q : ℤ) := by exact_mod_cast hq_eq
      have h2 : (b₁ : ℤ) = (g₀ : ℤ) * (c₁ : ℤ) := by exact_mod_cast hb₁_eq.symm
      have h3 : (b₂ : ℤ) = (g₀ : ℤ) * (c₂ : ℤ) := by exact_mod_cast hb₂_eq.symm
      rw [h1]
      convert hq_dvd using 1
      rw [h2, h3]; ring
    have hq1_dvd : (q₁ : ℤ) ∣ ((g₀ : ℤ) * ((c₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (c₁ : ℤ) ^ 2)) := by
      have hg₀_ne : (g₀ : ℤ) ≠ 0 := by exact_mod_cast (by omega : g₀ ≠ 0)
      rcases hq_div_g0sq with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      apply mul_left_cancel₀ hg₀_ne
      calc (g₀ : ℤ) * ((g₀ : ℤ) * ((c₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (c₁ : ℤ) ^ 2))
          = (g₀ : ℤ) ^ 2 * ((c₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (c₁ : ℤ) ^ 2) := by ring
        _ = (g₀ : ℤ) * (q₁ : ℤ) * k := hk
        _ = (g₀ : ℤ) * ((q₁ : ℤ) * k) := by ring
    have hm_dvd_g' : (m : ℤ) ∣ ((g' : ℤ) * ((c₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (c₁ : ℤ) ^ 2)) := by
      have hd_ne : (d : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hq1z : (q₁ : ℤ) = (d : ℤ) * (m : ℤ) := by exact_mod_cast hq₁_eq.symm
      have hg0z : (g₀ : ℤ) = (d : ℤ) * (g' : ℤ) := by exact_mod_cast hg₀_eq.symm
      rw [hq1z, hg0z] at hq1_dvd
      rcases hq1_dvd with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      apply mul_left_cancel₀ hd_ne
      linarith
    exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_mg')).dvd_of_dvd_mul_left hm_dvd_g'
  -- Show gcd(q1, gcd(c1, c2)) = 1, hence Coprime c1 m and Coprime c2 m
  have hcop_q1_c : Nat.Coprime q₁ (Nat.gcd c₁ c₂) := by
    have hgcd_c : Nat.gcd b₁ b₂ / g₀ = Nat.gcd c₁ c₂ := by
      have h1 : g₀ * Nat.gcd c₁ c₂ = Nat.gcd b₁ b₂ := by
        rw [← Nat.gcd_mul_left, hb₁_eq, hb₂_eq]
      rw [← h1, Nat.mul_div_cancel_left _ hg₀_pos]
    have h := Nat.coprime_div_gcd_div_gcd hg₀_pos (m := q) (n := Nat.gcd b₁ b₂)
    simpa only [g₀, q₁, hgcd_c] using h
  have hcop_c₁ : Nat.Coprime c₁ m := by
    by_contra hnc1
    obtain ⟨r, hr, hrgcd⟩ := Nat.exists_prime_and_dvd hnc1
    have hrc₁ : r ∣ c₁ := dvd_trans hrgcd (Nat.gcd_dvd_left _ _)
    have hrm : r ∣ m := dvd_trans hrgcd (Nat.gcd_dvd_right _ _)
    have hrc₁_z : (r : ℤ) ∣ ((lam₂ : ℤ) * (c₁ : ℤ) ^ 2) :=
      dvd_mul_of_dvd_right (dvd_pow (by exact_mod_cast hrc₁) (by norm_num)) _
    have hrm_z : (r : ℤ) ∣ ((c₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (c₁ : ℤ) ^ 2) :=
      dvd_trans (by exact_mod_cast hrm) hm_dvd_diff
    have hrc₂_sq : r ∣ c₂ ^ 2 := by
      have : (r : ℤ) ∣ (c₂ : ℤ) ^ 2 := by
        have := dvd_add hrm_z hrc₁_z; convert this using 1; ring
      exact_mod_cast this
    have hrc₂ : r ∣ c₂ := hr.dvd_of_dvd_pow hrc₂_sq
    have hrq₁ : r ∣ q₁ := dvd_trans hrm ⟨d, by rw [← hq₁_eq, mul_comm]⟩
    have hr1 : r ∣ 1 := by
      rw [← hcop_q1_c.gcd_eq_one]
      exact Nat.dvd_gcd hrq₁ (Nat.dvd_gcd hrc₁ hrc₂)
    exact hr.not_dvd_one hr1
  have hcop_c₂ : Nat.Coprime c₂ m := by
    by_contra hnc2
    obtain ⟨r, hr, hrgcd⟩ := Nat.exists_prime_and_dvd hnc2
    have hrc₂ : r ∣ c₂ := dvd_trans hrgcd (Nat.gcd_dvd_left _ _)
    have hrm : r ∣ m := dvd_trans hrgcd (Nat.gcd_dvd_right _ _)
    have hrc₂_z : (r : ℤ) ∣ (c₂ : ℤ) ^ 2 := dvd_pow (by exact_mod_cast hrc₂) (by norm_num)
    have hrm_z : (r : ℤ) ∣ ((c₂ : ℤ) ^ 2 - (lam₂ : ℤ) * (c₁ : ℤ) ^ 2) :=
      dvd_trans (by exact_mod_cast hrm) hm_dvd_diff
    have hrlamc₁ : r ∣ lam₂ * c₁ ^ 2 := by
      have : (r : ℤ) ∣ (lam₂ : ℤ) * (c₁ : ℤ) ^ 2 := by
        have := dvd_sub hrc₂_z hrm_z; convert this using 1; ring
      exact_mod_cast this
    have hrq : r ∣ q := dvd_trans hrm ⟨g₀ * d, by rw [← hgdm, mul_comm]⟩
    have hcop_rlam : Nat.Coprime r lam₂ := Nat.Coprime.coprime_dvd_left hrq hcop_lam.symm
    have hrc₁_sq : r ∣ c₁ ^ 2 := hcop_rlam.dvd_of_dvd_mul_left hrlamc₁
    have hrc₁ : r ∣ c₁ := hr.dvd_of_dvd_pow hrc₁_sq
    have hrq₁ : r ∣ q₁ := dvd_trans hrm ⟨d, by rw [← hq₁_eq, mul_comm]⟩
    have hr1 : r ∣ 1 := by
      rw [← hcop_q1_c.gcd_eq_one]
      exact Nat.dvd_gcd hrq₁ (Nat.dvd_gcd hrc₁ hrc₂)
    exact hr.not_dvd_one hr1
  exact ⟨hg₀_ge_z0, hg₀_le_P2, hg₀_dvd_q, hg₀_dvd_b₁, hg₀_dvd_b₂, hd_mem, hgdm, hm_pos,
    hc₁_mem, hc₂_mem, hcop_c₁, hcop_c₂, hm_dvd_diff⟩

/-- Upper bound on `boxNonCopCongCount` by splitting into large `g0 >= boxP1 X` (at most 9 pairs
    per `g0 | q`) and small `g0 in Icc z0 (boxP1 X - 1)` (counted via `setPairCount`). -/
lemma boxNonCopCongCount_le_split {X z₀ q lam₂ : ℕ}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hq : 1 ≤ q) (hcop_lam : Nat.Coprime lam₂ q) :
    (boxNonCopCongCount X z₀ q lam₂ : ℝ) ≤
      (∑ g₀ ∈ (Finset.Icc (boxP1 X) (boxP2 X)).filter (fun g₀ => g₀ ∣ q), (9 : ℝ)) +
      (∑ g₀ ∈ (Finset.Icc z₀ (boxP1 X - 1)).filter (fun g₀ => g₀ ∣ q),
        let d := Nat.gcd (q / g₀) g₀
        let m := (q / g₀) / d
        let R := roughInterval ((boxP1 X - 1) / g₀) (boxP2 X / g₀) z₀
        ∑ u ∈ sqRoots m lam₂, (setPairCount R R m u : ℝ)) := by
  classical
  -- Partition the non-coprime pair set by g0 = gcd(q, gcd(b1, b2)) in (Icc z0 (boxP2 X)).filter (· | q)
  set S := (boxRoughs X z₀ ×ˢ boxRoughs X z₀).filter
    (fun bb => ¬ Nat.Coprime bb.1 (2 * q) ∧
      ((2 * q : ℕ) : ℤ) ∣ ((bb.2 : ℤ) ^ 2 - (lam₂ : ℤ) * (bb.1 : ℤ) ^ 2))
  have hmaps : ∀ bb ∈ S, Nat.gcd q (Nat.gcd bb.1 bb.2) ∈
      (Finset.Icc z₀ (boxP2 X)).filter (fun g₀ => g₀ ∣ q) := by
    intro bb hbb
    have hf := Finset.mem_filter.mp hbb
    have hp := Finset.mem_product.mp hf.1
    have hprops := noncop_pair_factor_props hX hz₀ hq hcop_lam hp.1 hp.2 hf.2.1 hf.2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprops.1, hprops.2.1⟩, hprops.2.2.1⟩
  have hcard_fib : (S.card : ℝ) =
      ∑ g₀ ∈ (Finset.Icc z₀ (boxP2 X)).filter (fun g₀ => g₀ ∣ q),
        ((S.filter (fun bb => Nat.gcd q (Nat.gcd bb.1 bb.2) = g₀)).card : ℝ) := by
    have hnat := Finset.card_eq_sum_card_fiberwise hmaps
    exact_mod_cast hnat
  have hS_eq : boxNonCopCongCount X z₀ q lam₂ = S.card := by
    unfold boxNonCopCongCount; convert rfl
  rw [hS_eq, hcard_fib]
  -- Split Icc z0 (boxP2 X) into Icc z0 (boxP1 X - 1) and Icc (boxP1 X) (boxP2 X)
  have hP1_le_P2 : boxP1 X ≤ boxP2 X := (box_params_ge hX).2.1
  have hsplit : (Finset.Icc z₀ (boxP2 X)).filter (fun g₀ => g₀ ∣ q) ⊆
      ((Finset.Icc (boxP1 X) (boxP2 X)).filter (fun g₀ => g₀ ∣ q)) ∪
      ((Finset.Icc z₀ (boxP1 X - 1)).filter (fun g₀ => g₀ ∣ q)) := by
    intro g₀ hg₀
    have hf := Finset.mem_filter.mp hg₀
    have hI := Finset.mem_Icc.mp hf.1
    by_cases hge : boxP1 X ≤ g₀
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hge, hI.2⟩, hf.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hI.1, by omega⟩, hf.2⟩)
  have hdisj : Disjoint
      ((Finset.Icc (boxP1 X) (boxP2 X)).filter (fun g₀ => g₀ ∣ q))
      ((Finset.Icc z₀ (boxP1 X - 1)).filter (fun g₀ => g₀ ∣ q)) := by
    rw [Finset.disjoint_left]
    intro _g₀ h1 h2
    have hI1 := Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1
    have hI2 := Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1
    have hP1 : 4 ≤ boxP1 X := (box_params_ge hX).1
    omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
  rw [Finset.sum_union hdisj]
  refine add_le_add (Finset.sum_le_sum fun g₀ hg₀ => ?_) (Finset.sum_le_sum fun g₀ hg₀ => ?_)
  · -- Large g0: boxP1 X <= g0 <= boxP2 X, so at most 3 choices for b1/g0 and b2/g0 -> <= 9
    have hg₀I := Finset.mem_Icc.mp (Finset.mem_filter.mp hg₀).1
    have hP1 : 4 ≤ boxP1 X := (box_params_ge hX).1
    have hP23 : boxP2 X ≤ 3 * boxP1 X := by
      unfold boxP1 boxP2 at *
      set N := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))
      omega
    have hdiv3 : boxP2 X / g₀ ≤ 3 :=
      (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < g₀)).mpr (by nlinarith)
    have hle_card : (S.filter (fun bb => Nat.gcd q (Nat.gcd bb.1 bb.2) = g₀)).card ≤
        (Finset.Icc 1 3 ×ˢ Finset.Icc 1 3).card := by
      apply Finset.card_le_card_of_injOn (fun bb => (bb.1 / g₀, bb.2 / g₀))
      · intro bb hbb
        have hbf := Finset.mem_filter.mp hbb
        have hsf := Finset.mem_filter.mp hbf.1
        have hp := Finset.mem_product.mp hsf.1
        have hpr := noncop_pair_factor_props hX hz₀ hq hcop_lam hp.1 hp.2 hsf.2.1 hsf.2.2
        have hgb₁ : g₀ ∣ bb.1 := hbf.2 ▸ hpr.2.2.2.1
        have hgb₂ : g₀ ∣ bb.2 := hbf.2 ▸ hpr.2.2.2.2.1
        have hb₁I := Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1).1
        have hb₂I := Finset.mem_Icc.mp (Finset.mem_filter.mp hp.2).1
        have h1_pos : 1 ≤ bb.1 / g₀ :=
          Nat.pos_of_ne_zero (fun h0 => by
            have hmul : g₀ * (bb.1 / g₀) = bb.1 := Nat.mul_div_cancel' hgb₁
            rw [h0, mul_zero] at hmul; omega)
        have h2_pos : 1 ≤ bb.2 / g₀ :=
          Nat.pos_of_ne_zero (fun h0 => by
            have hmul : g₀ * (bb.2 / g₀) = bb.2 := Nat.mul_div_cancel' hgb₂
            rw [h0, mul_zero] at hmul; omega)
        have h1_le : bb.1 / g₀ ≤ 3 := (Nat.div_le_div_right hb₁I.2).trans hdiv3
        have h2_le : bb.2 / g₀ ≤ 3 := (Nat.div_le_div_right hb₂I.2).trans hdiv3
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1_pos, h1_le⟩,
          Finset.mem_Icc.mpr ⟨h2_pos, h2_le⟩⟩
      · intro bb₁ hbb₁ bb₂ hbb₂ heq
        have hbf₁ := Finset.mem_filter.mp hbb₁
        have hbf₂ := Finset.mem_filter.mp hbb₂
        have hsf₁ := Finset.mem_filter.mp hbf₁.1
        have hsf₂ := Finset.mem_filter.mp hbf₂.1
        have hp₁ := Finset.mem_product.mp hsf₁.1
        have hp₂ := Finset.mem_product.mp hsf₂.1
        have hpr₁ := noncop_pair_factor_props hX hz₀ hq hcop_lam hp₁.1 hp₁.2 hsf₁.2.1 hsf₁.2.2
        have hpr₂ := noncop_pair_factor_props hX hz₀ hq hcop_lam hp₂.1 hp₂.2 hsf₂.2.1 hsf₂.2.2
        have h1 : g₀ ∣ bb₁.1 := hbf₁.2 ▸ hpr₁.2.2.2.1
        have h2 : g₀ ∣ bb₁.2 := hbf₁.2 ▸ hpr₁.2.2.2.2.1
        have h3 : g₀ ∣ bb₂.1 := hbf₂.2 ▸ hpr₂.2.2.2.1
        have h4 : g₀ ∣ bb₂.2 := hbf₂.2 ▸ hpr₂.2.2.2.2.1
        have hfst : bb₁.1 / g₀ = bb₂.1 / g₀ := congrArg Prod.fst heq
        have hsnd : bb₁.2 / g₀ = bb₂.2 / g₀ := congrArg Prod.snd heq
        exact Prod.ext
          (by rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h3, hfst])
          (by rw [← Nat.mul_div_cancel' h2, ← Nat.mul_div_cancel' h4, hsnd])
    have hcard9 : (Finset.Icc 1 3 ×ˢ Finset.Icc 1 3).card = 9 := by decide
    rw [hcard9] at hle_card
    exact_mod_cast hle_card
  · -- Small g0: map (b1, b2) -> (b1/g0, b2/g0) into coprime congruence pairs mod m
    dsimp only
    set d := Nat.gcd (q / g₀) g₀
    set m := (q / g₀) / d
    set R := roughInterval ((boxP1 X - 1) / g₀) (boxP2 X / g₀) z₀
    have hg₀_dvd_q : g₀ ∣ q := (Finset.mem_filter.mp hg₀).2
    have hg₀I := Finset.mem_Icc.mp (Finset.mem_filter.mp hg₀).1
    have hg₀_pos : 0 < g₀ := by omega
    have hq₁_pos : 0 < q / g₀ :=
      Nat.pos_of_ne_zero (fun h0 => by
        have hmul : g₀ * (q / g₀) = q := Nat.mul_div_cancel' hg₀_dvd_q
        rw [h0, mul_zero] at hmul; omega)
    have hd_dvd_q₁ : d ∣ q / g₀ := Nat.gcd_dvd_left _ _
    have hm_pos : 1 ≤ m :=
      Nat.pos_of_ne_zero (fun h0 => by
        have hmul : d * m = q / g₀ := Nat.mul_div_cancel' hd_dvd_q₁
        rw [h0, mul_zero] at hmul; omega)
    -- Map fiber injectively into the coprime congruence set for (R, R, m, lam2)
    set T := (R ×ˢ R).filter (fun cc =>
      Nat.Coprime cc.1 m ∧ Nat.Coprime cc.2 m ∧
        (m : ℤ) ∣ ((cc.2 : ℤ) ^ 2 - (lam₂ : ℤ) * (cc.1 : ℤ) ^ 2))
    have hcard_le_T : (S.filter (fun bb => Nat.gcd q (Nat.gcd bb.1 bb.2) = g₀)).card ≤ T.card := by
      apply Finset.card_le_card_of_injOn (fun bb => (bb.1 / g₀, bb.2 / g₀))
      · intro bb hbb
        have hbf := Finset.mem_filter.mp hbb
        have hsf := Finset.mem_filter.mp hbf.1
        have hp := Finset.mem_product.mp hsf.1
        have hpr := noncop_pair_factor_props hX hz₀ hq hcop_lam hp.1 hp.2 hsf.2.1 hsf.2.2
        rcases hpr with ⟨_, _, _, _, _, _, _, _, hc₁, hc₂, hcop₁, hcop₂, hmdiv⟩
        rw [hbf.2] at hc₁ hc₂ hcop₁ hcop₂ hmdiv
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc₁, hc₂⟩, hcop₁, hcop₂, hmdiv⟩
      · intro bb₁ hbb₁ bb₂ hbb₂ heq
        have hbf₁ := Finset.mem_filter.mp hbb₁
        have hbf₂ := Finset.mem_filter.mp hbb₂
        have hsf₁ := Finset.mem_filter.mp hbf₁.1
        have hsf₂ := Finset.mem_filter.mp hbf₂.1
        have hp₁ := Finset.mem_product.mp hsf₁.1
        have hp₂ := Finset.mem_product.mp hsf₂.1
        have hpr₁ := noncop_pair_factor_props hX hz₀ hq hcop_lam hp₁.1 hp₁.2 hsf₁.2.1 hsf₁.2.2
        have hpr₂ := noncop_pair_factor_props hX hz₀ hq hcop_lam hp₂.1 hp₂.2 hsf₂.2.1 hsf₂.2.2
        have h1 : g₀ ∣ bb₁.1 := hbf₁.2 ▸ hpr₁.2.2.2.1
        have h2 : g₀ ∣ bb₁.2 := hbf₁.2 ▸ hpr₁.2.2.2.2.1
        have h3 : g₀ ∣ bb₂.1 := hbf₂.2 ▸ hpr₂.2.2.2.1
        have h4 : g₀ ∣ bb₂.2 := hbf₂.2 ▸ hpr₂.2.2.2.2.1
        have hfst : bb₁.1 / g₀ = bb₂.1 / g₀ := congrArg Prod.fst heq
        have hsnd : bb₁.2 / g₀ = bb₂.2 / g₀ := congrArg Prod.snd heq
        exact Prod.ext
          (by rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h3, hfst])
          (by rw [← Nat.mul_div_cancel' h2, ← Nat.mul_div_cancel' h4, hsnd])
    have hT_eq : T.card = ∑ u ∈ sqRoots m lam₂, setPairCount R R m u :=
      coprime_cong_count_eq_sum_setPairCount R R (m := m) (lam := lam₂) hm_pos
    rw [hT_eq] at hcard_le_T
    exact_mod_cast hcard_le_T

end NonCoprimeReduction

section NonCoprimeWeightedSum

/-- Aggregated weight `W(M, g0, d, m, r) = sum_{lam2 < 2*q, lam2 % m = r} gaussPairMult2 M q lam2`
    for `q = g0 * d * m`. -/
private noncomputable def aggMult (M q m r : ℕ) : ℕ :=
  ∑ lam₂ ∈ (Finset.range (2 * q)).filter (fun lam₂ => lam₂ % m = r), gaussPairMult2 M q lam₂

private lemma aggMult_le {M q m r : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q) (hm : 1 ≤ m) (hmd : m ∣ q) :
    (aggMult M q m r : ℝ) ≤ 1920 * (M : ℝ) / (m : ℝ) := by
  unfold aggMult
  have hterm : ∀ lam₂ ∈ (Finset.range (2 * q)).filter (fun lam₂ => lam₂ % m = r),
      (gaussPairMult2 M q lam₂ : ℝ) ≤ 960 * (M : ℝ) / (q : ℝ) := by
    intro lam₂ _
    have h1 : gaussPairMult2 M q lam₂ ≤ gaussPairMult M q (lam₂ % q) :=
      gaussPairMult2_le_gaussPairMult M q lam₂
    have h2 : gaussPairMult M q (lam₂ % q) ≤ 960 * M / q := gaussPairMult_le hM hq
    have h3 : ((960 * M / q : ℕ) : ℝ) ≤ 960 * (M : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < q))]
      exact_mod_cast Nat.div_mul_le_self (960 * M) q
    exact (by exact_mod_cast (h1.trans h2) : (gaussPairMult2 M q lam₂ : ℝ) ≤ _).trans h3
  have hcard : ((Finset.range (2 * q)).filter (fun lam₂ => lam₂ % m = r)).card ≤ 2 * (q / m) := by
    rcases hmd with ⟨k, hk⟩
    have hkm : q / m = k := by rw [hk, Nat.mul_div_cancel_left k (by omega)]
    rw [hkm]
    by_cases hrm : r < m
    · have hsub : (Finset.range (2 * q)).filter (fun lam₂ => lam₂ % m = r) ⊆
          (Finset.range (2 * k)).image (fun t => t * m + r) := by
        intro x hx
        have hf := Finset.mem_filter.mp hx
        have hxlt : x < 2 * q := Finset.mem_range.mp hf.1
        refine Finset.mem_image.mpr ⟨x / m, Finset.mem_range.mpr ?_, ?_⟩
        · have h1 : m * (x / m) ≤ x := Nat.mul_div_le x m
          have h2 : 2 * q = m * (2 * k) := by rw [hk]; ring
          nlinarith
        · have hdiv := Nat.div_add_mod x m
          rw [hf.2] at hdiv; linarith
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    · have hemp : (Finset.range (2 * q)).filter (fun lam₂ => lam₂ % m = r) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _; have := Nat.mod_lt x (by omega : 0 < m); omega
      rw [hemp]; simp
  push_cast
  calc (∑ lam₂ ∈ (Finset.range (2 * q)).filter (fun lam₂ => lam₂ % m = r), (gaussPairMult2 M q lam₂ : ℝ))
      ≤ ∑ _lam₂ ∈ (Finset.range (2 * q)).filter (fun lam₂ => lam₂ % m = r), (960 * (M : ℝ) / (q : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.range (2 * q)).filter (fun lam₂ => lam₂ % m = r)).card : ℝ) * (960 * (M : ℝ) / (q : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * (q / m) : ℕ) : ℝ) * (960 * (M : ℝ) / (q : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = 1920 * (M : ℝ) / (m : ℝ) := by
        have hqm : (m : ℝ) * ((q / m : ℕ) : ℝ) = (q : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hmd
        have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        push_cast; field_simp; nlinarith

private lemma sum_aggMult_le {M q m : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    (∑ r ∈ Finset.range m, (aggMult M q m r : ℝ)) ≤ 360 * (M : ℝ) := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.range (2 * q))
    (t := Finset.range m)
    (g := fun lam₂ => lam₂ % m)
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
    (fun lam₂ => (gaussPairMult2 M q lam₂ : ℝ))
  have hlhs : (∑ r ∈ Finset.range m, (aggMult M q m r : ℝ)) =
      ∑ lam₂ ∈ Finset.range (2 * q), (gaussPairMult2 M q lam₂ : ℝ) := by
    rw [← hfib]
    apply Finset.sum_congr rfl; intro r _
    unfold aggMult; push_cast; rfl
  rw [hlhs]
  have h1 : (∑ lam₂ ∈ Finset.range (2 * q), (gaussPairMult2 M q lam₂ : ℝ)) ≤
      ∑ lam₂ ∈ Finset.range (2 * q), (gaussPairMult M q (lam₂ % q) : ℝ) :=
    Finset.sum_le_sum (fun lam₂ _ => by exact_mod_cast gaussPairMult2_le_gaussPairMult M q lam₂)
  have hdouble : (∑ lam₂ ∈ Finset.range (2 * q), (gaussPairMult M q (lam₂ % q) : ℝ)) =
      2 * ∑ lam ∈ Finset.range q, (gaussPairMult M q lam : ℝ) := by
    have hsplit : Finset.range (2 * q) = Finset.range q ∪ (Finset.range q).image (fun lam => lam + q) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hx; by_cases hlt : x < q
        · exact Or.inl hlt
        · exact Or.inr ⟨x - q, by omega, by omega⟩
      · rintro (h | ⟨y, hy, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range q) ((Finset.range q).image (fun lam => lam + q)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_image] at hx1 hx2
      rcases hx2 with ⟨y, _, rfl⟩; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => by omega)]
    have ha : ∀ lam ∈ Finset.range q, (gaussPairMult M q (lam % q) : ℝ) = (gaussPairMult M q lam : ℝ) :=
      fun lam h => by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp h)]
    have hb : ∀ lam ∈ Finset.range q, (gaussPairMult M q ((lam + q) % q) : ℝ) = (gaussPairMult M q lam : ℝ) :=
      fun lam h => by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (Finset.mem_range.mp h)]
    rw [Finset.sum_congr rfl ha, Finset.sum_congr rfl hb]; ring
  rw [hdouble] at h1
  have h2 : (∑ lam ∈ Finset.range q, (gaussPairMult M q lam : ℝ)) ≤ 180 * (M : ℝ) := by
    exact_mod_cast sum_gaussPairMult_fixed_q_le hM hq
  linarith

/-- For fixed `(g0, d)` with `z0 <= g0 < boxP1 X` and `d | g0`, bound the error-term sum over
    `m in Icc 1 (2*M / (g0 * d))` via Cauchy-Schwarz and `roughInterval_fourth_moment_sum_bound`. -/
private lemma small_g0_err_sum_sq_le
    {ε Cd : ℝ} (hε : 0 < ε) (hCd_pos : 0 < Cd)
    (hdiv : ∀ k : ℕ, 1 ≤ k → ((Nat.divisors k).card : ℝ) ≤ Cd * (k : ℝ) ^ ε)
    {M g₀ d : ℕ} (hM : 1 ≤ M) (hg₀ : 1 ≤ g₀) (hd : 1 ≤ d)
    (R : Finset ℕ) :
    (∑ m ∈ Finset.Icc 1 (2 * M / (g₀ * d)),
      ∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
        (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) *
          ∑ u ∈ sqRoots m lam₂,
            |(setPairCount R R m u : ℝ) -
              ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ)|) ^ 2 ≤
      (2 * Cd * ((2 * M : ℕ) : ℝ) ^ ε *
        (691200 * (M : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1))) *
      (∑ m ∈ Finset.Icc 1 (2 * M),
        ∑ u ∈ (Finset.range m).filter (fun u => Nat.Coprime u m),
          ((setPairCount R R m u : ℝ) -
            ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ)) ^ 2) := by
  set Mset := Finset.Icc 1 (2 * M / (g₀ * d))
  let err : ℕ → ℕ → ℝ := fun m u =>
    (setPairCount R R m u : ℝ) -
      ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ)
  -- Step 1: Aggregate over lam2 % m = r, then partition by u coprime to m
  have hper_m : ∀ m ∈ Mset,
      (∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
        (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) * ∑ u ∈ sqRoots m lam₂, |err m u|) =
      ∑ u ∈ (Finset.range m).filter (fun u => Nat.Coprime u m),
        (aggMult M (g₀ * d * m) m (u ^ 2 % m) : ℝ) * |err m u| := by
    intro m hm
    have hm_pos : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
    set q := g₀ * d * m
    have hfib1 := Finset.sum_fiberwise_of_maps_to
      (s := Finset.range (2 * q))
      (t := Finset.range m)
      (g := fun lam₂ => lam₂ % m)
      (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hm_pos))
      (fun lam₂ => (gaussPairMult2 M q lam₂ : ℝ) * ∑ u ∈ sqRoots m lam₂, |err m u|)
    rw [← hfib1]
    have hstep1 : (∑ r ∈ Finset.range m,
        ∑ lam₂ ∈ (Finset.range (2 * q)).filter (fun lam₂ => lam₂ % m = r),
          (gaussPairMult2 M q lam₂ : ℝ) * ∑ u ∈ sqRoots m lam₂, |err m u|) =
        ∑ r ∈ Finset.range m, (aggMult M q m r : ℝ) * ∑ u ∈ sqRoots m r, |err m u| := by
      apply Finset.sum_congr rfl; intro r hr
      have hrlt : r < m := Finset.mem_range.mp hr
      have hcongr : ∀ lam₂ ∈ (Finset.range (2 * q)).filter (fun lam₂ => lam₂ % m = r),
          (gaussPairMult2 M q lam₂ : ℝ) * ∑ u ∈ sqRoots m lam₂, |err m u| =
          (gaussPairMult2 M q lam₂ : ℝ) * ∑ u ∈ sqRoots m r, |err m u| := by
        intro lam₂ hlam₂
        have hmod : lam₂ % m = r := (Finset.mem_filter.mp hlam₂).2
        have hsq_eq : sqRoots m lam₂ = sqRoots m r := by
          ext u; simp only [sqRoots, Finset.mem_filter, hmod, Nat.mod_eq_of_lt hrlt]
        rw [hsq_eq]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
      unfold aggMult; push_cast; rfl
    rw [hstep1]
    have hfib2 := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.range m).filter (fun u => Nat.Coprime u m))
      (t := Finset.range m)
      (g := fun u => u ^ 2 % m)
      (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hm_pos))
      (fun u => (aggMult M q m (u ^ 2 % m) : ℝ) * |err m u|)
    rw [← hfib2]
    apply Finset.sum_congr rfl; intro r hr
    have hrlt : r < m := Finset.mem_range.mp hr
    have hset_eq : ((Finset.range m).filter (fun u => Nat.Coprime u m)).filter
        (fun u => u ^ 2 % m = r) = sqRoots m r := by
      ext u; simp only [sqRoots, Finset.mem_filter, Nat.mod_eq_of_lt hrlt, and_assoc]
    rw [hset_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u hu
    have hu' := Finset.mem_filter.mp hu
    rw [hu'.2.2, Nat.mod_eq_of_lt hrlt]
  rw [Finset.sum_congr rfl hper_m]
  -- Step 2: Cauchy-Schwarz over Finset.sigma
  let S : Finset (Σ m : ℕ, ℕ) :=
    Mset.sigma (fun m => (Finset.range m).filter (fun u => Nat.Coprime u m))
  have hsig : (∑ m ∈ Mset, ∑ u ∈ (Finset.range m).filter (fun u => Nat.Coprime u m),
        (aggMult M (g₀ * d * m) m (u ^ 2 % m) : ℝ) * |err m u|) =
      ∑ p ∈ S, (aggMult M (g₀ * d * p.1) p.1 (p.2 ^ 2 % p.1) : ℝ) * |err p.1 p.2| := by
    rw [Finset.sum_sigma]
  rw [hsig]
  refine (Finset.sum_mul_sq_le_sq_mul_sq S
    (fun p => (aggMult M (g₀ * d * p.1) p.1 (p.2 ^ 2 % p.1) : ℝ))
    (fun p => |err p.1 p.2|)).trans ?_
  have hMset_sub : Mset ⊆ Finset.Icc 1 (2 * M) :=
    Finset.Icc_subset_Icc_right (Nat.div_le_self (2 * M) (g₀ * d))
  have hfac1 : (∑ p ∈ S, (aggMult M (g₀ * d * p.1) p.1 (p.2 ^ 2 % p.1) : ℝ) ^ 2) ≤
      2 * Cd * ((2 * M : ℕ) : ℝ) ^ ε *
        (691200 * (M : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1)) := by
    rw [Finset.sum_sigma]
    have hper_m1 : ∀ m ∈ Mset,
        (∑ u ∈ (Finset.range m).filter (fun u => Nat.Coprime u m),
          (aggMult M (g₀ * d * m) m (u ^ 2 % m) : ℝ) ^ 2) ≤
        2 * Cd * ((2 * M : ℕ) : ℝ) ^ ε *
          (691200 * (M : ℝ) ^ 2 / (m : ℝ)) := by
      intro m hm
      have hmI := Finset.mem_Icc.mp (hMset_sub hm)
      have hm_pos : 0 < m := by omega
      set q := g₀ * d * m
      have hq_pos : 1 ≤ q := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hm_pos
      have hmd : m ∣ q := ⟨g₀ * d, by ring⟩
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.range m).filter (fun u => Nat.Coprime u m))
        (t := Finset.range m)
        (g := fun u => u ^ 2 % m)
        (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hm_pos))
        (fun u => (aggMult M q m (u ^ 2 % m) : ℝ) ^ 2)
      rw [← hfib]
      have h1 : (∑ r ∈ Finset.range m,
          ∑ u ∈ ((Finset.range m).filter (fun u => Nat.Coprime u m)).filter (fun u => u ^ 2 % m = r),
            (aggMult M q m (u ^ 2 % m) : ℝ) ^ 2) ≤
          2 * Cd * ((2 * M : ℕ) : ℝ) ^ ε *
            ∑ r ∈ Finset.range m, (aggMult M q m r : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro r hr
        have hrlt : r < m := Finset.mem_range.mp hr
        have hset_eq : ((Finset.range m).filter (fun u => Nat.Coprime u m)).filter
            (fun u => u ^ 2 % m = r) = sqRoots m r := by
          ext u; simp only [sqRoots, Finset.mem_filter, Nat.mod_eq_of_lt hrlt, and_assoc]
        rw [hset_eq]
        have hconst : ∀ u ∈ sqRoots m r, (aggMult M q m (u ^ 2 % m) : ℝ) ^ 2 = (aggMult M q m r : ℝ) ^ 2 := by
          intro u hu; rw [(Finset.mem_filter.mp hu).2.2, Nat.mod_eq_of_lt hrlt]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hc1 : ((sqRoots m r).card : ℝ) ≤ 2 * ((Nat.divisors m).card : ℝ) := by
          exact_mod_cast sq_roots_mod_count_le m r hmI.1
        have hc2 := hdiv m hmI.1
        have hc3 : (m : ℝ) ^ ε ≤ ((2 * M : ℕ) : ℝ) ^ ε :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmI.2) hε.le
        nlinarith [hCd_pos]
      have h2 : (∑ r ∈ Finset.range m, (aggMult M q m r : ℝ) ^ 2) ≤ 691200 * (M : ℝ) ^ 2 / (m : ℝ) := by
        have hsq_le : ∀ r ∈ Finset.range m,
            (aggMult M q m r : ℝ) ^ 2 ≤ (1920 * (M : ℝ) / (m : ℝ)) * (aggMult M q m r : ℝ) := by
          intro r _
          rw [sq]
          exact mul_le_mul_of_nonneg_right (aggMult_le hM hq_pos hmI.1 hmd) (Nat.cast_nonneg _)
        calc (∑ r ∈ Finset.range m, (aggMult M q m r : ℝ) ^ 2)
            ≤ ∑ r ∈ Finset.range m, (1920 * (M : ℝ) / (m : ℝ)) * (aggMult M q m r : ℝ) :=
              Finset.sum_le_sum hsq_le
          _ = (1920 * (M : ℝ) / (m : ℝ)) * ∑ r ∈ Finset.range m, (aggMult M q m r : ℝ) := by
              rw [← Finset.mul_sum]
          _ ≤ (1920 * (M : ℝ) / (m : ℝ)) * (360 * (M : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_aggMult_le hM hq_pos hmI.1) (by positivity)
          _ = 691200 * (M : ℝ) ^ 2 / (m : ℝ) := by ring
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc (∑ m ∈ Mset, ∑ u ∈ (Finset.range m).filter (fun u => Nat.Coprime u m),
            (aggMult M (g₀ * d * m) m (u ^ 2 % m) : ℝ) ^ 2)
        ≤ ∑ m ∈ Mset, 2 * Cd * ((2 * M : ℕ) : ℝ) ^ ε *
            (691200 * (M : ℝ) ^ 2 / (m : ℝ)) := Finset.sum_le_sum hper_m1
      _ = 2 * Cd * ((2 * M : ℕ) : ℝ) ^ ε * (691200 * (M : ℝ) ^ 2) *
            ∑ m ∈ Mset, (1 : ℝ) / (m : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
      _ ≤ 2 * Cd * ((2 * M : ℕ) : ℝ) ^ ε * (691200 * (M : ℝ) ^ 2) *
            ∑ m ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (m : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hMset_sub (fun _ _ _ => by positivity))
            (by positivity)
      _ ≤ 2 * Cd * ((2 * M : ℕ) : ℝ) ^ ε * (691200 * (M : ℝ) ^ 2) *
            (Real.log ((2 * M : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_log_add_one (D := 2 * M) (by omega)) (by positivity)
      _ = _ := by ring
  have hfac2 : (∑ p ∈ S, |err p.1 p.2| ^ 2) ≤
      ∑ m ∈ Finset.Icc 1 (2 * M),
        ∑ u ∈ (Finset.range m).filter (fun u => Nat.Coprime u m), (err m u) ^ 2 := by
    rw [Finset.sum_sigma]
    have hsq : ∀ m ∈ Mset,
        (∑ u ∈ (Finset.range m).filter (fun u => Nat.Coprime u m), |err m u| ^ 2) =
        ∑ u ∈ (Finset.range m).filter (fun u => Nat.Coprime u m), (err m u) ^ 2 :=
      fun _ _ => Finset.sum_congr rfl (fun _ _ => sq_abs _)
    rw [Finset.sum_congr rfl hsq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hMset_sub
      (fun _ _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  exact mul_le_mul hfac1 hfac2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)

/-- Per-`(g0, d)` square-root error bound for small `g0 in Icc z0 (boxP1 X - 1)`. -/
private lemma small_g0_err_per_gd_le
    {ε Cd C_r : ℝ} (hε : 0 < ε) (hCd_pos : 0 < Cd) (hCr_pos : 0 < C_r)
    (hdiv : ∀ k : ℕ, 1 ≤ k → ((Nat.divisors k).card : ℝ) ≤ Cd * (k : ℝ) ^ ε)
    (hreq : ∀ (P₁ P₂ z₀ k Q₀ Q : ℕ), 1 ≤ P₁ → P₁ ≤ P₂ → 2 ≤ z₀ → 2 ≤ Q₀ → Q₀ ≤ Q →
      let E : ℝ := (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
      (∑ m ∈ Finset.Icc 1 Q, (1 / (Nat.totient m : ℝ)) *
        (letI : DecidablePred (fun χ : DirichletCharacter ℂ m => χ ≠ 1) := Classical.decPred _;
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (fun χ => χ ≠ 1),
          ‖∑ a ∈ roughInterval P₁ P₂ z₀, χ (a : ZMod m)‖ ^ 4)) ≤
      C_r * (Q : ℝ) ^ (3 * ε) * (Real.log (Q : ℝ) + 1) *
        ((Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4 +
          (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 +
          (P₂ : ℝ) ^ (6 * ε) * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (P₂ : ℝ) ^ 2)))
    {X z₀ M k Q₀ g₀ d : ℕ}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hM : 1 ≤ M) (hQ₀ : 2 ≤ Q₀) (hQ₀Q : Q₀ ≤ 2 * M)
    (hg₀ : g₀ ∈ Finset.Icc z₀ (boxP1 X - 1)) (hd : d ∈ Nat.divisors g₀) :
    let P₂ := boxP2 X
    let Q := 2 * M
    let E : ℝ := (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
    let K := Real.sqrt (1382400 * Cd * C_r)
    let R := roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀
    (∑ m ∈ Finset.Icc 1 (Q / (g₀ * d)),
      ∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
        (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) *
          ∑ u ∈ sqRoots m lam₂,
            |(setPairCount R R m u : ℝ) -
              ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ)|) ≤
    K * (Q : ℝ) ^ (2 * ε) * (M : ℝ) * (Real.log (Q : ℝ) + 1) *
      (Real.sqrt (Q₀ : ℝ) * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 * E ^ 2 +
        Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
          (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 +
        (P₂ : ℝ) ^ (3 * ε) * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 / Real.sqrt (Q₀ : ℝ) +
        (P₂ : ℝ) ^ (3 * ε) * Real.sqrt (Q : ℝ) * ((P₂ : ℝ) / (g₀ : ℝ))) := by
  dsimp only
  set P₂ := boxP2 X
  set Q := 2 * M
  set E : ℝ := (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
  set K := Real.sqrt (1382400 * Cd * C_r)
  have hP1_ge : 4 ≤ boxP1 X := (box_params_ge hX).1
  have hP1_le_P2 : boxP1 X ≤ P₂ := (box_params_ge hX).2.1
  have hP2_ge1 : (1 : ℝ) ≤ (P₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ P₂)
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) + 1 := by linarith [Real.log_nonneg hQ_ge1]
  have hlogP2_nn : 0 ≤ Real.log (P₂ : ℝ) + 1 := by linarith [Real.log_nonneg hP2_ge1]
  have hE_nn : 0 ≤ E := by
    dsimp only [E]
    have : 0 ≤ Real.log (z₀ : ℝ) + 1 := by
      linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₀) : (1 : ℝ) ≤ (z₀ : ℝ))]
    positivity
  have hg₀I := Finset.mem_Icc.mp hg₀
  have hg₀_pos : 0 < g₀ := by omega
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hg₀_pos
  set L_g := (boxP1 X - 1) / g₀
  set R_g := P₂ / g₀
  set R := roughInterval L_g R_g z₀
  have hLg_ge1 : 1 ≤ L_g := (Nat.le_div_iff_mul_le hg₀_pos).mpr (by omega)
  have hLg_le_Rg : L_g ≤ R_g := Nat.div_le_div_right (by omega)
  have hRg_le_real : (R_g : ℝ) ≤ (P₂ : ℝ) / (g₀ : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hg₀_pos)]
    exact_mod_cast Nat.div_mul_le_self P₂ g₀
  have hRg_le_P2 : (R_g : ℝ) ≤ (P₂ : ℝ) := by exact_mod_cast Nat.div_le_self P₂ g₀
  have hcs := small_g0_err_sum_sq_le hε hCd_pos hdiv hM (g₀ := g₀) (d := d) (by omega) (by omega) R
  have hl2 : (∑ m ∈ Finset.Icc 1 Q, ∑ u ∈ (Finset.range m).filter (fun u => Nat.Coprime u m),
        ((setPairCount R R m u : ℝ) -
          ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ)) ^ 2) ≤
      C_r * (Q : ℝ) ^ (3 * ε) * (Real.log (Q : ℝ) + 1) *
        ((Q₀ : ℝ) * (((P₂ : ℝ) / (g₀ : ℝ)) * E) ^ 4 +
          (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 +
          (P₂ : ℝ) ^ (6 * ε) *
            (((P₂ : ℝ) / (g₀ : ℝ)) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2)) := by
    have hstepA : (∑ m ∈ Finset.Icc 1 Q, ∑ u ∈ (Finset.range m).filter (fun u => Nat.Coprime u m),
          ((setPairCount R R m u : ℝ) -
            ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ)) ^ 2) ≤
        ∑ m ∈ Finset.Icc 1 Q, (1 / (Nat.totient m : ℝ)) *
          (letI : DecidablePred (fun χ : DirichletCharacter ℂ m => χ ≠ 1) := Classical.decPred _;
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (fun χ => χ ≠ 1),
            ‖∑ a ∈ R, χ (a : ZMod m)‖ ^ 4) := by
      apply Finset.sum_le_sum; intro m hm
      have h := setPairCount_l2_le_fourth_moments R R m (Finset.mem_Icc.mp hm).1
      linarith
    refine hstepA.trans ((hreq L_g R_g z₀ k Q₀ Q hLg_ge1 hLg_le_Rg (by omega) hQ₀ hQ₀Q).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hlogR_le : Real.log (R_g : ℝ) + 1 ≤ Real.log (P₂ : ℝ) + 1 := by
      have hRg_pos : (0 : ℝ) < (R_g : ℝ) := by exact_mod_cast (by omega : 0 < R_g)
      linarith [Real.log_le_log hRg_pos hRg_le_P2]
    have ht1 : (Q₀ : ℝ) * ((R_g : ℝ) * E) ^ 4 ≤ (Q₀ : ℝ) * (((P₂ : ℝ) / (g₀ : ℝ)) * E) ^ 4 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hRg_le_real hE_nn) 4)
        (by positivity)
    have ht2 : (Q₀ : ℝ) * (Real.log (R_g : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 ≤
        (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogR_le (by positivity)) (by positivity)
    have ht3 : (R_g : ℝ) ^ (6 * ε) * ((R_g : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (R_g : ℝ) ^ 2) ≤
        (P₂ : ℝ) ^ (6 * ε) *
          (((P₂ : ℝ) / (g₀ : ℝ)) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2) :=
      mul_le_mul
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hRg_le_P2 (by positivity))
        (add_le_add
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hRg_le_real 4) (by positivity))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hRg_le_real 2) (by positivity)))
        (by positivity) (by positivity)
    linarith
  set t1 := Real.sqrt (Q₀ : ℝ) * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 * E ^ 2
  set t2 := Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
    (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2
  set t3 := (P₂ : ℝ) ^ (3 * ε) * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 / Real.sqrt (Q₀ : ℝ)
  set t4 := (P₂ : ℝ) ^ (3 * ε) * Real.sqrt (Q : ℝ) * ((P₂ : ℝ) / (g₀ : ℝ))
  have ht1_nn : 0 ≤ t1 := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have ht2_nn : 0 ≤ t2 := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (sq_nonneg _)
  have ht3_nn : 0 ≤ t3 := div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _))
    (Real.sqrt_nonneg _)
  have ht4_nn : 0 ≤ t4 := mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.sqrt_nonneg _)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hA_sq : (∑ m ∈ Finset.Icc 1 (Q / (g₀ * d)),
        ∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
          (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) *
            ∑ u ∈ sqRoots m lam₂,
              |(setPairCount R R m u : ℝ) -
                ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ)|) ^ 2 ≤
      (K * (Q : ℝ) ^ (2 * ε) * (M : ℝ) * (Real.log (Q : ℝ) + 1) * (t1 + t2 + t3 + t4)) ^ 2 := by
    have hQpow : (Q : ℝ) ^ ε * (Q : ℝ) ^ (3 * ε) =
        ((Q : ℝ) ^ (2 * ε)) ^ 2 := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < (Q : ℝ)), ← Real.rpow_natCast,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1; push_cast; ring
    have hKsq : K ^ 2 = 1382400 * Cd * C_r := Real.sq_sqrt (by positivity)
    have hcs2 := hcs.trans (mul_le_mul_of_nonneg_left hl2 (by positivity))
    have ht1_sq : t1 ^ 2 = (Q₀ : ℝ) * (((P₂ : ℝ) / (g₀ : ℝ)) * E) ^ 4 := by
      dsimp only [t1]; rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    have ht2_sq : t2 ^ 2 = (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) *
        (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 := by
      dsimp only [t2]
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hlogP2_nn]; ring
    have ht3_sq : t3 ^ 2 = (P₂ : ℝ) ^ (6 * ε) * (((P₂ : ℝ) / (g₀ : ℝ)) ^ 4 / (Q₀ : ℝ)) := by
      dsimp only [t3]
      rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Real.rpow_natCast,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      have h1000 : (3 * ε) * (2 : ℕ) = 6 * ε := by push_cast; ring
      rw [h1000]; ring
    have ht4_sq : t4 ^ 2 = (P₂ : ℝ) ^ (6 * ε) * ((Q : ℝ) * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2) := by
      dsimp only [t4]
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Real.rpow_natCast,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      have h1000 : (3 * ε) * (2 : ℕ) = 6 * ε := by push_cast; ring
      rw [h1000]; ring
    have hsum_sq : t1 ^ 2 + t2 ^ 2 + t3 ^ 2 + t4 ^ 2 ≤ (t1 + t2 + t3 + t4) ^ 2 := by
      have hdiff : (t1 + t2 + t3 + t4) ^ 2 - (t1 ^ 2 + t2 ^ 2 + t3 ^ 2 + t4 ^ 2) =
          2 * (t1 * t2 + t1 * t3 + t1 * t4 + t2 * t3 + t2 * t4 + t3 * t4) := by ring
      have hcross : 0 ≤ 2 * (t1 * t2 + t1 * t3 + t1 * t4 + t2 * t3 + t2 * t4 + t3 * t4) :=
        mul_nonneg (by norm_num)
          (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
            (mul_nonneg ht1_nn ht2_nn) (mul_nonneg ht1_nn ht3_nn))
            (mul_nonneg ht1_nn ht4_nn)) (mul_nonneg ht2_nn ht3_nn))
            (mul_nonneg ht2_nn ht4_nn)) (mul_nonneg ht3_nn ht4_nn))
      linarith
    have hrew : (2 * Cd * (Q : ℝ) ^ ε *
          (691200 * (M : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1))) *
        (C_r * (Q : ℝ) ^ (3 * ε) * (Real.log (Q : ℝ) + 1) *
          ((Q₀ : ℝ) * (((P₂ : ℝ) / (g₀ : ℝ)) * E) ^ 4 +
            (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 +
            (P₂ : ℝ) ^ (6 * ε) *
              (((P₂ : ℝ) / (g₀ : ℝ)) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2))) =
        (K * (Q : ℝ) ^ (2 * ε) * (M : ℝ) * (Real.log (Q : ℝ) + 1)) ^ 2 *
          (t1 ^ 2 + t2 ^ 2 + t3 ^ 2 + t4 ^ 2) := by
      rw [ht1_sq, ht2_sq, ht3_sq, ht4_sq]
      have hQ2 : (K * (Q : ℝ) ^ (2 * ε) * (M : ℝ) * (Real.log (Q : ℝ) + 1)) ^ 2 =
          K ^ 2 * ((Q : ℝ) ^ (2 * ε)) ^ 2 * (M : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 := by ring
      rw [hQ2, hKsq, ← hQpow]; ring
    have hstepB : (K * (Q : ℝ) ^ (2 * ε) * (M : ℝ) * (Real.log (Q : ℝ) + 1)) ^ 2 *
          (t1 ^ 2 + t2 ^ 2 + t3 ^ 2 + t4 ^ 2) ≤
        (K * (Q : ℝ) ^ (2 * ε) * (M : ℝ) * (Real.log (Q : ℝ) + 1) * (t1 + t2 + t3 + t4)) ^ 2 := by
      rw [mul_pow (K * (Q : ℝ) ^ (2 * ε) * (M : ℝ) * (Real.log (Q : ℝ) + 1)) (t1 + t2 + t3 + t4) 2]
      exact mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
    exact hcs2.trans (hrew.le.trans hstepB)
  have hrhs_nn : 0 ≤ K * (Q : ℝ) ^ (2 * ε) * (M : ℝ) * (Real.log (Q : ℝ) + 1) *
      (t1 + t2 + t3 + t4) :=
    mul_nonneg (by positivity) (add_nonneg (add_nonneg (add_nonneg ht1_nn ht2_nn) ht3_nn) ht4_nn)
  exact le_of_pow_le_pow_left₀ (by norm_num) hrhs_nn hA_sq

/-- Complete bound for the non-coprime weighted congruence sum over `q in Icc 1 (2*M)`,
    `lam2 in range (2*q)` with `Coprime lam2 q`. -/
theorem sum_gaussPairMult2_boxNonCopCongCount_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C_nc : ℝ, 0 < C_nc ∧ ∀ (X z₀ M k Q₀ : ℕ),
      100000 ≤ X → 3 ≤ z₀ → 1 ≤ M → 2 ≤ Q₀ → Q₀ ≤ 2 * M →
      let P₂ := boxP2 X
      let Q := 2 * M
      let E : ℝ := (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
      (∑ q ∈ Finset.Icc 1 (2 * M), ∑ lam₂ ∈ Finset.range (2 * q),
        if Nat.Coprime lam₂ q then
          (gaussPairMult2 M q lam₂ : ℝ) * (boxNonCopCongCount X z₀ q lam₂ : ℝ)
        else 0) ≤
      19440 * (M : ℝ) ^ 2 +
      92160 * (M : ℝ) * (P₂ : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 / (Nat.sqrt z₀ : ℝ) +
      C_nc * (Q : ℝ) ^ (2 * ε) * (M : ℝ) * (Real.log (Q : ℝ) + 1) *
        (Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2 / (Nat.sqrt z₀ : ℝ) +
          Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
            (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) +
          (P₂ : ℝ) ^ (3 * ε) * (P₂ : ℝ) ^ 2 / (Real.sqrt (Q₀ : ℝ) * (Nat.sqrt z₀ : ℝ)) +
          (P₂ : ℝ) ^ (3 * ε) * Real.sqrt (Q : ℝ) * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) ^ 2) := by
  obtain ⟨Cd, hCd_pos, hdiv⟩ := divisor_card_le_rpow (ε := ε) hε
  obtain ⟨C_r, hCr_pos, hreq⟩ := roughInterval_fourth_moment_sum_bound ε hε
  set K := Real.sqrt (1382400 * Cd * C_r)
  refine ⟨8 * K, by positivity, fun X z₀ M k Q₀ hX hz₀ hM hQ₀ hQ₀Q => ?_⟩
  dsimp only
  set P₂ := boxP2 X
  set Q := 2 * M
  set E : ℝ := (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
  have hP1_ge : 4 ≤ boxP1 X := (box_params_ge hX).1
  have hP1_le_P2 : boxP1 X ≤ P₂ := (box_params_ge hX).2.1
  have hP2_ge1 : (1 : ℝ) ≤ (P₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ P₂)
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) + 1 := by linarith [Real.log_nonneg hQ_ge1]
  have hlogP2_nn : 0 ≤ Real.log (P₂ : ℝ) + 1 := by linarith [Real.log_nonneg hP2_ge1]
  have hE_nn : 0 ≤ E := by
    dsimp only [E]
    have : 0 ≤ Real.log (z₀ : ℝ) + 1 := by
      linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₀) : (1 : ℝ) ≤ (z₀ : ℝ))]
    positivity
  -- Step 1: Apply boxNonCopCongCount_le_split to each (q, lam2)
  have hstep1 : (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
        if Nat.Coprime lam₂ q then
          (gaussPairMult2 M q lam₂ : ℝ) * (boxNonCopCongCount X z₀ q lam₂ : ℝ)
        else 0) ≤
      (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
        (gaussPairMult2 M q lam₂ : ℝ) *
          ∑ g₀ ∈ (Finset.Icc (boxP1 X) P₂).filter (fun g₀ => g₀ ∣ q), (9 : ℝ)) +
      (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
        (gaussPairMult2 M q lam₂ : ℝ) *
          ∑ g₀ ∈ (Finset.Icc z₀ (boxP1 X - 1)).filter (fun g₀ => g₀ ∣ q),
            let d := Nat.gcd (q / g₀) g₀
            let m := (q / g₀) / d
            let R := roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀
            ∑ u ∈ sqRoots m lam₂, (setPairCount R R m u : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro q hq
    have hqI := Finset.mem_Icc.mp hq
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro lam₂ _
    by_cases hcop : Nat.Coprime lam₂ q
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcop h)]
      have hsp := boxNonCopCongCount_le_split hX hz₀ hqI.1 hcop
      have hmul := mul_le_mul_of_nonneg_left hsp (Nat.cast_nonneg (gaussPairMult2 M q lam₂))
      linarith
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcop)]
      positivity
  -- Step 2: Bound the large g0 sum <= 19440 * M^2
  have hlarge : (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
        (gaussPairMult2 M q lam₂ : ℝ) *
          ∑ g₀ ∈ (Finset.Icc (boxP1 X) P₂).filter (fun g₀ => g₀ ∣ q), (9 : ℝ)) ≤
      19440 * (M : ℝ) ^ 2 := by
    have h1 : ∀ q ∈ Finset.Icc 1 Q,
        (∑ lam₂ ∈ Finset.range (2 * q), (gaussPairMult2 M q lam₂ : ℝ) *
          ∑ g₀ ∈ (Finset.Icc (boxP1 X) P₂).filter (fun g₀ => g₀ ∣ q), (9 : ℝ)) ≤
        3240 * (M : ℝ) * (((Finset.Icc (boxP1 X) P₂).filter (fun g₀ => g₀ ∣ q)).card : ℝ) := by
      intro q hq
      have hqI := Finset.mem_Icc.mp hq
      rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      have hsum_lam : (∑ lam₂ ∈ Finset.range (2 * q), (gaussPairMult2 M q lam₂ : ℝ)) ≤ 360 * (M : ℝ) := by
        have := sum_aggMult_le (M := M) (q := q) (m := 1) hM hqI.1 (by omega)
        simp only [Finset.range_one, Finset.sum_singleton, aggMult, Nat.mod_one, Finset.filter_true] at this
        push_cast at this; exact this
      have hmul := mul_le_mul_of_nonneg_right hsum_lam (by positivity : 0 ≤
        (((Finset.Icc (boxP1 X) P₂).filter (fun g₀ => g₀ ∣ q)).card : ℝ) * 9)
      linarith
    have h2 : (∑ q ∈ Finset.Icc 1 Q,
          (((Finset.Icc (boxP1 X) P₂).filter (fun g₀ => g₀ ∣ q)).card : ℝ)) ≤ 6 * (M : ℝ) := by
      have hswap : (∑ q ∈ Finset.Icc 1 Q,
            (((Finset.Icc (boxP1 X) P₂).filter (fun g₀ => g₀ ∣ q)).card : ℝ)) =
          ∑ g₀ ∈ Finset.Icc (boxP1 X) P₂,
            (((Finset.Icc 1 Q).filter (fun q => g₀ ∣ q)).card : ℝ) := by
        simp_rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_comm
      rw [hswap]
      have hper_g : ∀ g₀ ∈ Finset.Icc (boxP1 X) P₂,
          (((Finset.Icc 1 Q).filter (fun q => g₀ ∣ q)).card : ℝ) ≤ (Q : ℝ) / (boxP1 X : ℝ) := by
        intro g₀ hg₀
        have hg₀I := Finset.mem_Icc.mp hg₀
        have hg₀_pos : 0 < g₀ := by omega
        have hcard : ((Finset.Icc 1 Q).filter (fun q => g₀ ∣ q)).card = Q / g₀ := by
          have hcard_icc : (Finset.Icc 1 (Q / g₀)).card = Q / g₀ := by simp [Nat.card_Icc]
          rw [← hcard_icc]
          symm
          apply Finset.card_bij (fun k _ => g₀ * k)
          · intro k hk
            have hkI := Finset.mem_Icc.mp hk
            have hgk : g₀ * k ≤ Q := by have := (Nat.le_div_iff_mul_le hg₀_pos).mp hkI.2; linarith
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hgk⟩, dvd_mul_right g₀ k⟩
          · intro k₁ _ k₂ _ h; exact Nat.eq_of_mul_eq_mul_left hg₀_pos h
          · intro q hq
            have hf := Finset.mem_filter.mp hq
            have hqI := Finset.mem_Icc.mp hf.1
            rcases hf.2 with ⟨k, rfl⟩
            refine ⟨k, Finset.mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hg₀_pos).mpr (by linarith)⟩, rfl⟩
            by_contra h0; have hk0 : k = 0 := by omega
            rw [hk0, mul_zero] at hqI; omega
        rw [hcard]
        have hdiv1 : ((Q / g₀ : ℕ) : ℝ) ≤ (Q : ℝ) / (g₀ : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast hg₀_pos)]
          exact_mod_cast Nat.div_mul_le_self Q g₀
        have hdiv2 : (Q : ℝ) / (g₀ : ℝ) ≤ (Q : ℝ) / (boxP1 X : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 0 < boxP1 X))
            (by exact_mod_cast hg₀I.1)
        exact hdiv1.trans hdiv2
      calc (∑ g₀ ∈ Finset.Icc (boxP1 X) P₂, (((Finset.Icc 1 Q).filter (fun q => g₀ ∣ q)).card : ℝ))
          ≤ ∑ _g₀ ∈ Finset.Icc (boxP1 X) P₂, (Q : ℝ) / (boxP1 X : ℝ) := Finset.sum_le_sum hper_g
        _ = ((Finset.Icc (boxP1 X) P₂).card : ℝ) * ((Q : ℝ) / (boxP1 X : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * (boxP1 X : ℝ)) * ((Q : ℝ) / (boxP1 X : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hP23 : P₂ ≤ 3 * boxP1 X := by
              change boxP2 X ≤ 3 * boxP1 X
              unfold boxP1 boxP2 at *
              set N := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))
              omega
            have hcard_le : (Finset.Icc (boxP1 X) P₂).card ≤ 3 * boxP1 X := by
              rw [Nat.card_Icc]; omega
            exact_mod_cast hcard_le
        _ = 6 * (M : ℝ) := by
            have hP1_ne : (boxP1 X : ℝ) ≠ 0 := by exact_mod_cast (by omega : boxP1 X ≠ 0)
            have hQ_r : (Q : ℝ) = 2 * (M : ℝ) := by push_cast [Q]; ring
            rw [hQ_r]; field_simp; ring
    calc (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
            (gaussPairMult2 M q lam₂ : ℝ) *
              ∑ g₀ ∈ (Finset.Icc (boxP1 X) P₂).filter (fun g₀ => g₀ ∣ q), (9 : ℝ))
        ≤ ∑ q ∈ Finset.Icc 1 Q, 3240 * (M : ℝ) *
            (((Finset.Icc (boxP1 X) P₂).filter (fun g₀ => g₀ ∣ q)).card : ℝ) := Finset.sum_le_sum h1
      _ = 3240 * (M : ℝ) * ∑ q ∈ Finset.Icc 1 Q,
            (((Finset.Icc (boxP1 X) P₂).filter (fun g₀ => g₀ ∣ q)).card : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ 3240 * (M : ℝ) * (6 * (M : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 19440 * (M : ℝ) ^ 2 := by ring
  -- Step 3: Reindex the small g0 sum by (g0, d, m) with q = g0 * d * m
  have hsmall_reindex : (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
        (gaussPairMult2 M q lam₂ : ℝ) *
          ∑ g₀ ∈ (Finset.Icc z₀ (boxP1 X - 1)).filter (fun g₀ => g₀ ∣ q),
            let d := Nat.gcd (q / g₀) g₀
            let m := (q / g₀) / d
            let R := roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀
            ∑ u ∈ sqRoots m lam₂, (setPairCount R R m u : ℝ)) ≤
      ∑ g₀ ∈ Finset.Icc z₀ (boxP1 X - 1), ∑ d ∈ Nat.divisors g₀,
        let R := roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀
        ∑ m ∈ Finset.Icc 1 (Q / (g₀ * d)),
          ∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
            (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) *
              ∑ u ∈ sqRoots m lam₂, (setPairCount R R m u : ℝ) := by
    -- Swap q and g0 first
    have hswap1 : (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
          (gaussPairMult2 M q lam₂ : ℝ) *
            ∑ g₀ ∈ (Finset.Icc z₀ (boxP1 X - 1)).filter (fun g₀ => g₀ ∣ q),
              let d := Nat.gcd (q / g₀) g₀
              let m := (q / g₀) / d
              let R := roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀
              ∑ u ∈ sqRoots m lam₂, (setPairCount R R m u : ℝ)) =
        ∑ g₀ ∈ Finset.Icc z₀ (boxP1 X - 1),
          ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => g₀ ∣ q),
            let d := Nat.gcd (q / g₀) g₀
            let m := (q / g₀) / d
            let R := roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀
            ∑ lam₂ ∈ Finset.range (2 * q),
              (gaussPairMult2 M q lam₂ : ℝ) * ∑ u ∈ sqRoots m lam₂, (setPairCount R R m u : ℝ) := by
      have h1 : ∀ q ∈ Finset.Icc 1 Q,
          (∑ lam₂ ∈ Finset.range (2 * q), (gaussPairMult2 M q lam₂ : ℝ) *
            ∑ g₀ ∈ (Finset.Icc z₀ (boxP1 X - 1)).filter (fun g₀ => g₀ ∣ q),
              let d := Nat.gcd (q / g₀) g₀
              let m := (q / g₀) / d
              let R := roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀
              ∑ u ∈ sqRoots m lam₂, (setPairCount R R m u : ℝ)) =
          ∑ g₀ ∈ (Finset.Icc z₀ (boxP1 X - 1)).filter (fun g₀ => g₀ ∣ q),
            ∑ lam₂ ∈ Finset.range (2 * q), (gaussPairMult2 M q lam₂ : ℝ) *
              (let d := Nat.gcd (q / g₀) g₀
              let m := (q / g₀) / d
              let R := roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀
              ∑ u ∈ sqRoots m lam₂, (setPairCount R R m u : ℝ)) := by
        intro q _
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      rw [Finset.sum_congr rfl h1]
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap1]
    apply Finset.sum_le_sum; intro g₀ hg₀
    have hg₀I := Finset.mem_Icc.mp hg₀
    have hg₀_pos : 0 < g₀ := by omega
    set R := roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀
    -- Partition q by d = gcd(q / g0, g0) in Nat.divisors g0
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.Icc 1 Q).filter (fun q => g₀ ∣ q))
      (t := Nat.divisors g₀)
      (g := fun q => Nat.gcd (q / g₀) g₀)
      (fun q _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by omega⟩)
      (fun q =>
        let d := Nat.gcd (q / g₀) g₀
        let m := (q / g₀) / d
        ∑ lam₂ ∈ Finset.range (2 * q),
          (gaussPairMult2 M q lam₂ : ℝ) * ∑ u ∈ sqRoots m lam₂, (setPairCount R R m u : ℝ))
    rw [← hfib]
    apply Finset.sum_le_sum; intro d hd
    have hd' := Nat.mem_divisors.mp hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd'.1 hg₀_pos
    -- Inject q -> m = (q / g0) / d into Icc 1 (Q / (g0 * d))
    have hinj : (∑ q ∈ ((Finset.Icc 1 Q).filter (fun q => g₀ ∣ q)).filter
          (fun q => Nat.gcd (q / g₀) g₀ = d),
        let d' := Nat.gcd (q / g₀) g₀
        let m := (q / g₀) / d'
        ∑ lam₂ ∈ Finset.range (2 * q),
          (gaussPairMult2 M q lam₂ : ℝ) * ∑ u ∈ sqRoots m lam₂, (setPairCount R R m u : ℝ)) =
      ∑ m ∈ (((Finset.Icc 1 Q).filter (fun q => g₀ ∣ q)).filter
          (fun q => Nat.gcd (q / g₀) g₀ = d)).image (fun q => (q / g₀) / d),
        ∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
          (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) * ∑ u ∈ sqRoots m lam₂, (setPairCount R R m u : ℝ) := by
      symm
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl; intro q hq
        have hf := Finset.mem_filter.mp hq
        have hq_dvd : g₀ ∣ q := (Finset.mem_filter.mp hf.1).2
        have hd_eq : Nat.gcd (q / g₀) g₀ = d := hf.2
        have hdm : d * ((q / g₀) / d) = q / g₀ := Nat.mul_div_cancel' (hd_eq ▸ Nat.gcd_dvd_left _ _)
        have hq_eq : g₀ * d * ((q / g₀) / d) = q := by rw [mul_assoc, hdm, Nat.mul_div_cancel' hq_dvd]
        dsimp only
        rw [hd_eq, hq_eq]
      · intro q₁ hq₁ q₂ hq₂ heq
        have hf₁ := Finset.mem_filter.mp hq₁
        have hf₂ := Finset.mem_filter.mp hq₂
        have h1 : g₀ * d * ((q₁ / g₀) / d) = q₁ := by
          rw [mul_assoc, Nat.mul_div_cancel' (hf₁.2 ▸ Nat.gcd_dvd_left _ _),
            Nat.mul_div_cancel' (Finset.mem_filter.mp hf₁.1).2]
        have h2 : g₀ * d * ((q₂ / g₀) / d) = q₂ := by
          rw [mul_assoc, Nat.mul_div_cancel' (hf₂.2 ▸ Nat.gcd_dvd_left _ _),
            Nat.mul_div_cancel' (Finset.mem_filter.mp hf₂.1).2]
        dsimp only at heq
        rw [← h1, ← h2, heq]
    rw [hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
      have hf := Finset.mem_filter.mp hq
      have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hf.1).1
      have hq_eq : g₀ * d * ((q / g₀) / d) = q := by
        rw [mul_assoc, Nat.mul_div_cancel' (hf.2 ▸ Nat.gcd_dvd_left _ _),
          Nat.mul_div_cancel' (Finset.mem_filter.mp hf.1).2]
      refine Finset.mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le (by nlinarith)).mpr (by nlinarith)⟩
      exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hq_eq; omega)
    · intro _ _ _; exact Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)))
  -- Step 4: Split each (g0, d, m) inner sum into main term + error term
  have hsmall_split : (∑ g₀ ∈ Finset.Icc z₀ (boxP1 X - 1), ∑ d ∈ Nat.divisors g₀,
        let R := roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀
        ∑ m ∈ Finset.Icc 1 (Q / (g₀ * d)),
          ∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
            (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) *
              ∑ u ∈ sqRoots m lam₂, (setPairCount R R m u : ℝ)) ≤
      (∑ g₀ ∈ Finset.Icc z₀ (boxP1 X - 1), ∑ d ∈ Nat.divisors g₀,
        let R := roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀
        ∑ m ∈ Finset.Icc 1 (Q / (g₀ * d)),
          ∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
            (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) *
              ∑ u ∈ sqRoots m lam₂,
                ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ)) +
      (∑ g₀ ∈ Finset.Icc z₀ (boxP1 X - 1), ∑ d ∈ Nat.divisors g₀,
        let R := roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀
        ∑ m ∈ Finset.Icc 1 (Q / (g₀ * d)),
          ∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
            (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) *
              ∑ u ∈ sqRoots m lam₂,
                |(setPairCount R R m u : ℝ) -
                  ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ)|) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro g₀ _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro d _
    dsimp only
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro m _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro lam₂ _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro u _
    have htri := le_abs_self ((setPairCount (roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀)
      (roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀) m u : ℝ) -
      ((coprimeCard (roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀) m : ℝ) *
        (coprimeCard (roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀) m : ℝ)) /
        (Nat.totient m : ℝ))
    linarith
  -- Step 5: Bound the small g0 main term
  have hsmall_main : (∑ g₀ ∈ Finset.Icc z₀ (boxP1 X - 1), ∑ d ∈ Nat.divisors g₀,
        let R := roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀
        ∑ m ∈ Finset.Icc 1 (Q / (g₀ * d)),
          ∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
            (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) *
              ∑ u ∈ sqRoots m lam₂,
                ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ)) ≤
      92160 * (M : ℝ) * (P₂ : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 / (Nat.sqrt z₀ : ℝ) := by
    have hper_gd : ∀ g₀ ∈ Finset.Icc z₀ (boxP1 X - 1), ∀ d ∈ Nat.divisors g₀,
        (let R := roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀
        ∑ m ∈ Finset.Icc 1 (Q / (g₀ * d)),
          ∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
            (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) *
              ∑ u ∈ sqRoots m lam₂,
                ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ)) ≤
        11520 * (M : ℝ) * (P₂ : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 / ((g₀ : ℝ) ^ 2) := by
      intro g₀ hg₀ d hd
      dsimp only
      have hg₀I := Finset.mem_Icc.mp hg₀
      have hg₀_pos : 0 < g₀ := by omega
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hg₀_pos
      set R := roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀
      have hR_card : (R.card : ℝ) ≤ (P₂ : ℝ) / (g₀ : ℝ) := by
        have h1 : R.card ≤ P₂ / g₀ := by
          have h2 : R.card ≤ (Finset.Icc ((boxP1 X - 1) / g₀ + 1) (P₂ / g₀)).card :=
            Finset.card_filter_le _ _
          have h3 : (Finset.Icc ((boxP1 X - 1) / g₀ + 1) (P₂ / g₀)).card ≤ P₂ / g₀ :=
            (Finset.card_le_card (Finset.Icc_subset_Icc_left (Nat.le_add_left 1 _))).trans
              (by simp [Nat.card_Icc])
          exact h2.trans h3
        have h2 : ((P₂ / g₀ : ℕ) : ℝ) ≤ (P₂ : ℝ) / (g₀ : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast hg₀_pos)]
          exact_mod_cast Nat.div_mul_le_self P₂ g₀
        exact (by exact_mod_cast h1 : (R.card : ℝ) ≤ _).trans h2
      have hper_m : ∀ m ∈ Finset.Icc 1 (Q / (g₀ * d)),
          (∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
            (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) *
              ∑ u ∈ sqRoots m lam₂,
                ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ)) ≤
          720 * (M : ℝ) * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 *
            (((Nat.divisors m).card : ℝ) / (Nat.totient m : ℝ)) := by
        intro m hm
        have hmI := Finset.mem_Icc.mp hm
        have hq_pos : 1 ≤ g₀ * d * m := Nat.mul_pos (Nat.mul_pos hg₀_pos hd_pos) (by omega)
        have hcop_le : (coprimeCard R m : ℝ) ≤ (P₂ : ℝ) / (g₀ : ℝ) := by
          have : coprimeCard R m ≤ R.card := Finset.card_filter_le _ _
          exact (by exact_mod_cast this : (coprimeCard R m : ℝ) ≤ _).trans hR_card
        have hterm : ∀ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
            (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) *
              (∑ u ∈ sqRoots m lam₂,
                ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ)) ≤
            (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) *
              (2 * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 * (((Nat.divisors m).card : ℝ) / (Nat.totient m : ℝ))) := by
          intro lam₂ _
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [Finset.sum_const, nsmul_eq_mul]
          have hsqc : ((sqRoots m lam₂).card : ℝ) ≤ 2 * ((Nat.divisors m).card : ℝ) := by
            exact_mod_cast sq_roots_mod_count_le m lam₂ hmI.1
          have hcsq : (coprimeCard R m : ℝ) * (coprimeCard R m : ℝ) ≤ ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 := by
            rw [sq]; exact mul_le_mul hcop_le hcop_le (Nat.cast_nonneg _) (by positivity)
          have hdiv : ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ) ≤
              ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 / (Nat.totient m : ℝ) :=
            div_le_div_of_nonneg_right hcsq (Nat.cast_nonneg _)
          calc ((sqRoots m lam₂).card : ℝ) *
                (((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ))
              ≤ (2 * ((Nat.divisors m).card : ℝ)) * (((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 / (Nat.totient m : ℝ)) :=
                mul_le_mul hsqc hdiv (by positivity) (by positivity)
            _ = 2 * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 * (((Nat.divisors m).card : ℝ) / (Nat.totient m : ℝ)) := by
                ring
        have hsum_lam : (∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
              (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ)) ≤ 360 * (M : ℝ) := by
          have := sum_aggMult_le (M := M) (q := g₀ * d * m) (m := 1) hM hq_pos (by omega)
          simp only [Finset.range_one, Finset.sum_singleton, aggMult, Nat.mod_one, Finset.filter_true] at this
          push_cast at this; exact this
        calc (∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
              (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) *
                ∑ u ∈ sqRoots m lam₂,
                  ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ))
            ≤ (∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)), (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ)) *
                (2 * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 * (((Nat.divisors m).card : ℝ) / (Nat.totient m : ℝ))) := by
              rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
          _ ≤ (360 * (M : ℝ)) *
                (2 * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 * (((Nat.divisors m).card : ℝ) / (Nat.totient m : ℝ))) :=
              mul_le_mul_of_nonneg_right hsum_lam (by positivity)
          _ = 720 * (M : ℝ) * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 *
                (((Nat.divisors m).card : ℝ) / (Nat.totient m : ℝ)) := by ring
      have hsub : Finset.Icc 1 (Q / (g₀ * d)) ⊆ Finset.Icc 1 Q :=
        Finset.Icc_subset_Icc_right (Nat.div_le_self Q (g₀ * d))
      calc (∑ m ∈ Finset.Icc 1 (Q / (g₀ * d)),
              ∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
                (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) *
                  ∑ u ∈ sqRoots m lam₂,
                    ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ))
          ≤ 720 * (M : ℝ) * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 *
              ∑ m ∈ Finset.Icc 1 (Q / (g₀ * d)), ((Nat.divisors m).card : ℝ) / (Nat.totient m : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hper_m
        _ ≤ 720 * (M : ℝ) * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 *
              ∑ m ∈ Finset.Icc 1 Q, ((Nat.divisors m).card : ℝ) / (Nat.totient m : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by positivity)
        _ ≤ 720 * (M : ℝ) * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 * (16 * (Real.log (Q : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_divisors_div_totient_le (by omega)) (by positivity)
        _ = 11520 * (M : ℝ) * (P₂ : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 / ((g₀ : ℝ) ^ 2) := by
            rw [div_pow]; ring
    calc (∑ g₀ ∈ Finset.Icc z₀ (boxP1 X - 1), ∑ d ∈ Nat.divisors g₀,
            let R := roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀
            ∑ m ∈ Finset.Icc 1 (Q / (g₀ * d)),
              ∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
                (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) *
                  ∑ u ∈ sqRoots m lam₂,
                    ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ))
        ≤ ∑ g₀ ∈ Finset.Icc z₀ (boxP1 X - 1),
            ((Nat.divisors g₀).card : ℝ) *
              (11520 * (M : ℝ) * (P₂ : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 / ((g₀ : ℝ) ^ 2)) := by
          apply Finset.sum_le_sum; intro g₀ hg₀
          calc (∑ d ∈ Nat.divisors g₀, _)
              ≤ ∑ _d ∈ Nat.divisors g₀,
                  (11520 * (M : ℝ) * (P₂ : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 / ((g₀ : ℝ) ^ 2)) :=
                Finset.sum_le_sum (fun d hd => hper_gd g₀ hg₀ d hd)
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 11520 * (M : ℝ) * (P₂ : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 *
            ∑ g₀ ∈ Finset.Icc z₀ (boxP1 X - 1), ((Nat.divisors g₀).card : ℝ) / ((g₀ : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro g₀ _; ring
      _ ≤ 11520 * (M : ℝ) * (P₂ : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 * (8 / (Nat.sqrt z₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_divisors_div_sq_from_le (by omega)) (by positivity)
      _ = 92160 * (M : ℝ) * (P₂ : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 / (Nat.sqrt z₀ : ℝ) := by ring
  -- Step 6: Bound the small g0 error term
  have hsmall_err : (∑ g₀ ∈ Finset.Icc z₀ (boxP1 X - 1), ∑ d ∈ Nat.divisors g₀,
        let R := roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀
        ∑ m ∈ Finset.Icc 1 (Q / (g₀ * d)),
          ∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
            (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) *
              ∑ u ∈ sqRoots m lam₂,
                |(setPairCount R R m u : ℝ) -
                  ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ)|) ≤
      8 * K * (Q : ℝ) ^ (2 * ε) * (M : ℝ) * (Real.log (Q : ℝ) + 1) *
        (Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2 / (Nat.sqrt z₀ : ℝ) +
          Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
            (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) +
          (P₂ : ℝ) ^ (3 * ε) * (P₂ : ℝ) ^ 2 / (Real.sqrt (Q₀ : ℝ) * (Nat.sqrt z₀ : ℝ)) +
          (P₂ : ℝ) ^ (3 * ε) * Real.sqrt (Q : ℝ) * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) ^ 2) := by
    have hper_gd : ∀ g₀ ∈ Finset.Icc z₀ (boxP1 X - 1), ∀ d ∈ Nat.divisors g₀,
        (let R := roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀
        ∑ m ∈ Finset.Icc 1 (Q / (g₀ * d)),
          ∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
            (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) *
              ∑ u ∈ sqRoots m lam₂,
                |(setPairCount R R m u : ℝ) -
                  ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ)|) ≤
        K * (Q : ℝ) ^ (2 * ε) * (M : ℝ) * (Real.log (Q : ℝ) + 1) *
          (Real.sqrt (Q₀ : ℝ) * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 * E ^ 2 +
            Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
              (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 +
            (P₂ : ℝ) ^ (3 * ε) * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 / Real.sqrt (Q₀ : ℝ) +
            (P₂ : ℝ) ^ (3 * ε) * Real.sqrt (Q : ℝ) * ((P₂ : ℝ) / (g₀ : ℝ))) :=
      fun g₀ hg₀ d hd =>
        small_g0_err_per_gd_le hε hCd_pos hCr_pos hdiv hreq hX hz₀ hM hQ₀ hQ₀Q hg₀ hd
    -- Sum hper_gd over d in Nat.divisors g0 and g0 in Icc z0 (boxP1 X - 1)
    have hsub_P2 : Finset.Icc z₀ (boxP1 X - 1) ⊆ Finset.Icc 1 P₂ :=
      Finset.Icc_subset_Icc (by omega) (by omega)
    have hsum_d2 : (∑ g₀ ∈ Finset.Icc z₀ (boxP1 X - 1), ((Nat.divisors g₀).card : ℝ) / ((g₀ : ℝ) ^ 2)) ≤
        8 / (Nat.sqrt z₀ : ℝ) := sum_divisors_div_sq_from_le (by omega)
    have hsum_d0 : (∑ g₀ ∈ Finset.Icc z₀ (boxP1 X - 1), ((Nat.divisors g₀).card : ℝ)) ≤
        (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_P2 (fun _ _ _ => Nat.cast_nonneg _)).trans
        (sum_divisors_le (by omega))
    have hsum_d1 : (∑ g₀ ∈ Finset.Icc z₀ (boxP1 X - 1), ((Nat.divisors g₀).card : ℝ) / (g₀ : ℝ)) ≤
        (Real.log (P₂ : ℝ) + 1) ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_P2 (fun _ _ _ => by positivity)).trans
        (sum_divisors_div_self_le (by omega))
    set F := K * (Q : ℝ) ^ (2 * ε) * (M : ℝ) * (Real.log (Q : ℝ) + 1)
    have hstep_sum : (∑ g₀ ∈ Finset.Icc z₀ (boxP1 X - 1), ∑ d ∈ Nat.divisors g₀,
          let R := roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀
          ∑ m ∈ Finset.Icc 1 (Q / (g₀ * d)),
            ∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
              (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) *
                ∑ u ∈ sqRoots m lam₂,
                  |(setPairCount R R m u : ℝ) -
                    ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ)|) ≤
        F * ((Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2) * (8 / (Nat.sqrt z₀ : ℝ)) +
          (Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
            (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2) * ((P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1)) +
          ((P₂ : ℝ) ^ (3 * ε) * (P₂ : ℝ) ^ 2 / Real.sqrt (Q₀ : ℝ)) * (8 / (Nat.sqrt z₀ : ℝ)) +
          ((P₂ : ℝ) ^ (3 * ε) * Real.sqrt (Q : ℝ) * (P₂ : ℝ)) * (Real.log (P₂ : ℝ) + 1) ^ 2) := by
      have h1 : (∑ g₀ ∈ Finset.Icc z₀ (boxP1 X - 1), ∑ d ∈ Nat.divisors g₀,
            let R := roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀
            ∑ m ∈ Finset.Icc 1 (Q / (g₀ * d)),
              ∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
                (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) *
                  ∑ u ∈ sqRoots m lam₂,
                    |(setPairCount R R m u : ℝ) -
                      ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ)|) ≤
          F * ∑ g₀ ∈ Finset.Icc z₀ (boxP1 X - 1),
            ((Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2) * (((Nat.divisors g₀).card : ℝ) / ((g₀ : ℝ) ^ 2)) +
              (Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
                (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2) * ((Nat.divisors g₀).card : ℝ) +
              ((P₂ : ℝ) ^ (3 * ε) * (P₂ : ℝ) ^ 2 / Real.sqrt (Q₀ : ℝ)) *
                (((Nat.divisors g₀).card : ℝ) / ((g₀ : ℝ) ^ 2)) +
              ((P₂ : ℝ) ^ (3 * ε) * Real.sqrt (Q : ℝ) * (P₂ : ℝ)) *
                (((Nat.divisors g₀).card : ℝ) / (g₀ : ℝ))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro g₀ hg₀
        calc (∑ d ∈ Nat.divisors g₀,
              let R := roughInterval ((boxP1 X - 1) / g₀) (P₂ / g₀) z₀
              ∑ m ∈ Finset.Icc 1 (Q / (g₀ * d)),
                ∑ lam₂ ∈ Finset.range (2 * (g₀ * d * m)),
                  (gaussPairMult2 M (g₀ * d * m) lam₂ : ℝ) *
                    ∑ u ∈ sqRoots m lam₂,
                      |(setPairCount R R m u : ℝ) -
                        ((coprimeCard R m : ℝ) * (coprimeCard R m : ℝ)) / (Nat.totient m : ℝ)|)
            ≤ ∑ _d ∈ Nat.divisors g₀,
                F * (Real.sqrt (Q₀ : ℝ) * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 * E ^ 2 +
                  Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
                    (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 +
                  (P₂ : ℝ) ^ (3 * ε) * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 / Real.sqrt (Q₀ : ℝ) +
                  (P₂ : ℝ) ^ (3 * ε) * Real.sqrt (Q : ℝ) * ((P₂ : ℝ) / (g₀ : ℝ))) :=
              Finset.sum_le_sum (fun d hd => hper_gd g₀ hg₀ d hd)
          _ = ((Nat.divisors g₀).card : ℝ) *
                (F * (Real.sqrt (Q₀ : ℝ) * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 * E ^ 2 +
                  Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
                    (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 +
                  (P₂ : ℝ) ^ (3 * ε) * ((P₂ : ℝ) / (g₀ : ℝ)) ^ 2 / Real.sqrt (Q₀ : ℝ) +
                  (P₂ : ℝ) ^ (3 * ε) * Real.sqrt (Q : ℝ) * ((P₂ : ℝ) / (g₀ : ℝ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = _ := by rw [div_pow]; ring
      refine h1.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have ha := mul_le_mul_of_nonneg_left hsum_d2 (by positivity : 0 ≤ Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2)
      have hb := mul_le_mul_of_nonneg_left hsum_d0 (by positivity : 0 ≤ Real.sqrt (Q₀ : ℝ) *
        Real.sqrt (Real.log (P₂ : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2)
      have hc := mul_le_mul_of_nonneg_left hsum_d2 (by positivity : 0 ≤ (P₂ : ℝ) ^ (3 * ε) *
        (P₂ : ℝ) ^ 2 / Real.sqrt (Q₀ : ℝ))
      have hd := mul_le_mul_of_nonneg_left hsum_d1 (by positivity : 0 ≤ (P₂ : ℝ) ^ (3 * ε) *
        Real.sqrt (Q : ℝ) * (P₂ : ℝ))
      linarith
    refine hstep_sum.trans ?_
    have hF_nn : 0 ≤ F := by positivity
    have ht1_nn : 0 ≤ Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2 / (Nat.sqrt z₀ : ℝ) := by positivity
    have ht2_nn : 0 ≤ Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
        (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) := by positivity
    have ht3_nn : 0 ≤ (P₂ : ℝ) ^ (3 * ε) * (P₂ : ℝ) ^ 2 / (Real.sqrt (Q₀ : ℝ) * (Nat.sqrt z₀ : ℝ)) := by
      positivity
    have ht4_nn : 0 ≤ (P₂ : ℝ) ^ (3 * ε) * Real.sqrt (Q : ℝ) * (P₂ : ℝ) *
        (Real.log (P₂ : ℝ) + 1) ^ 2 := by positivity
    have hrew_rhs : 8 * K * (Q : ℝ) ^ (2 * ε) * (M : ℝ) * (Real.log (Q : ℝ) + 1) *
        (Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2 / (Nat.sqrt z₀ : ℝ) +
          Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
            (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) +
          (P₂ : ℝ) ^ (3 * ε) * (P₂ : ℝ) ^ 2 / (Real.sqrt (Q₀ : ℝ) * (Nat.sqrt z₀ : ℝ)) +
          (P₂ : ℝ) ^ (3 * ε) * Real.sqrt (Q : ℝ) * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) ^ 2) =
        F * (8 * (Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2 / (Nat.sqrt z₀ : ℝ) +
          Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
            (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) +
          (P₂ : ℝ) ^ (3 * ε) * (P₂ : ℝ) ^ 2 / (Real.sqrt (Q₀ : ℝ) * (Nat.sqrt z₀ : ℝ)) +
          (P₂ : ℝ) ^ (3 * ε) * Real.sqrt (Q : ℝ) * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) ^ 2)) := by
      dsimp only [F]; ring
    rw [hrew_rhs]
    apply mul_le_mul_of_nonneg_left _ hF_nn
    have h1 : (Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2) * (8 / (Nat.sqrt z₀ : ℝ)) =
        8 * (Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2 / (Nat.sqrt z₀ : ℝ)) := by ring
    have h3 : ((P₂ : ℝ) ^ (3 * ε) * (P₂ : ℝ) ^ 2 / Real.sqrt (Q₀ : ℝ)) * (8 / (Nat.sqrt z₀ : ℝ)) =
        8 * ((P₂ : ℝ) ^ (3 * ε) * (P₂ : ℝ) ^ 2 / (Real.sqrt (Q₀ : ℝ) * (Nat.sqrt z₀ : ℝ))) := by ring
    linarith
  linarith

end NonCoprimeWeightedSum

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
