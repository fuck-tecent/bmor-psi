import Conjectures.Goldbach.AlpogeResearchContactKummerLarge.KummerBase

namespace KummerLarge

open Finset

theorem groupBound (N : ℕ) (hN : 2 ≤ N) :
    let S := (Finset.Icc (1:ℕ) (N-1)).filter fun x => Nat.Prime x ∧ Nat.Prime (N-x)
    let B := S.filter fun x => N ≤ (Nat.gcd (x-1) (N-x+1))^2
    B.card ≤ ∑ d ∈ (N.divisors.filter fun d => N ≤ d^2), (input N d).card := by
  intro S B
  let D (x : ℕ) := Nat.gcd (x-1) (N-x+1)
  let f (x : ℕ) : Σ _ : ℕ, ℕ := ⟨D x, (x-1) / D x⟩
  have recov (x : ℕ) (hx : x ∈ B) : (f x).1 * (f x).2 + 1 = x := by
    have h1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
    change D x * ((x-1) / D x) + 1 = x
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    omega
  rw [← card_sigma]
  apply card_le_card_of_injOn f
  · intro x hx
    change x ∈ B at hx
    obtain ⟨hs, hd⟩ := mem_filter.mp hx
    obtain ⟨hi, hp⟩ := mem_filter.mp hs
    obtain ⟨h1, h2⟩ := mem_Icc.mp hi
    have dv : D x ∣ N := by
      have h : D x ∣ (x-1) + (N-x+1) :=
        dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      rwa [show (x-1) + (N-x+1) = N by omega] at h
    have hr := recov x hx
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dv, by omega⟩, hd⟩,
      mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩⟩
    · by_contra! he
      have hl := Nat.mul_le_mul_left (f x).1 he
      rw [Nat.mul_div_cancel' dv] at hl
      omega
    · rwa [hr]
  · intro x hx y hy h
    calc
      x = (f x).1 * (f x).2 + 1 := (recov x hx).symm
      _ = (f y).1 * (f y).2 + 1 := by rw [h]
      _ = y := recov y hy

end KummerLarge
