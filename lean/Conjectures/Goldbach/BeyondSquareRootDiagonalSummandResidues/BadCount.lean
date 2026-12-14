import Mathlib

namespace GBDiag

theorem affine_count {q : ℕ} (hq : 0 < q) (a b l r : ℤ) (hc : Nat.Coprime q a.natAbs) :
    (((Finset.Icc l r).filter (fun u => (q : ℤ) ∣ a * u + b)).card : ℝ) ≤
      ((Finset.Icc l r).card : ℝ) / q + 1 := by
  let S := (Finset.Icc l r).filter (fun u => (q : ℤ) ∣ a * u + b)
  let N := (Finset.Icc l r).card
  let f : ℤ → ℕ := fun u => (u - l).toNat / q
  have hmaps : Set.MapsTo f (S : Set ℤ) (Finset.range (N / q + 1) : Set ℕ) := by
    intro u hu
    simp only [Finset.mem_coe, Finset.mem_range]
    have huIcc : u ∈ Finset.Icc l r := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1
    have hlu : l ≤ u := (Finset.mem_Icc.mp huIcc).1
    have hur : u ≤ r := (Finset.mem_Icc.mp huIcc).2
    have hle : (u - l).toNat ≤ N := by
      dsimp only [N]
      rw [Int.card_Icc]
      omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hle)
  have hinj : Set.InjOn f (S : Set ℤ) := by
    intro u₁ hu₁ u₂ hu₂ hfeq
    have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)
    have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)
    have hlu₁ : l ≤ u₁ := (Finset.mem_Icc.mp h1.1).1
    have hlu₂ : l ≤ u₂ := (Finset.mem_Icc.mp h2.1).1
    have hdvd_sub : (q : ℤ) ∣ a * (u₁ - u₂) := by
      have hsub : (q : ℤ) ∣ (a * u₁ + b) - (a * u₂ + b) := dvd_sub h1.2 h2.2
      rwa [show (a * u₁ + b) - (a * u₂ + b) = a * (u₁ - u₂) by ring] at hsub
    have hdvd_nat : q ∣ (u₁ - u₂).natAbs := by
      have hnat : (q : ℤ).natAbs ∣ (a * (u₁ - u₂)).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd_sub
      rw [Int.natAbs_natCast, Int.natAbs_mul] at hnat
      exact hc.dvd_of_dvd_mul_left hnat
    have hlt : (u₁ - u₂).natAbs < q := by
      have hk1_le : q * ((u₁ - l).toNat / q) ≤ (u₁ - l).toNat := Nat.mul_div_le _ _
      have hk1_lt : (u₁ - l).toNat < q * ((u₁ - l).toNat / q) + q := by
        simpa [Nat.mul_succ] using Nat.lt_mul_div_succ (u₁ - l).toNat hq
      have hk2_le : q * ((u₂ - l).toNat / q) ≤ (u₂ - l).toNat := Nat.mul_div_le _ _
      have hk2_lt : (u₂ - l).toNat < q * ((u₂ - l).toNat / q) + q := by
        simpa [Nat.mul_succ] using Nat.lt_mul_div_succ (u₂ - l).toNat hq
      have heq : (u₁ - l).toNat / q = (u₂ - l).toNat / q := hfeq
      rw [heq] at hk1_le hk1_lt
      omega
    have hzero : (u₁ - u₂).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_nat hlt
    omega
  have hcard : S.card ≤ N / q + 1 := by
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn f hmaps hinj
  have hcardR : (S.card : ℝ) ≤ ((N / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast hcard
  have hdiv : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / q := by
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    rw [le_div_iff₀ hqR]
    exact_mod_cast Nat.div_mul_le_self N q
  exact hcardR.trans (add_le_add hdiv le_rfl)

end GBDiag
