import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.PhaseDefs

/- TriPrimeGcd -/
section

/-! Divisor averaging on the positive and signed frequency intervals. -/

namespace Tri
open Finset

theorem sum_gcd (c R : ℕ) (hc : 0 < c) :
    (∑ u ∈ Icc 1 R, c.gcd u) ≤ R * c.divisors.card := by
  calc
    _ ≤ ∑ u ∈ Icc 1 R, ∑ d ∈ c.divisors, if d ∣ u then d else 0 := by
      refine sum_le_sum fun u _ => ?_
      have hmem := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left c u, hc.ne'⟩
      simpa only [ite_eq_left (Nat.gcd_dvd_right c u)] using
        (single_le_sum (f := fun d => if d ∣ u then d else 0)
          (fun _ _ => Nat.zero_le _) hmem)
    _ ≤ ∑ _ ∈ c.divisors, R := by
      rw [sum_comm]
      refine sum_le_sum fun d _ => ?_
      have he : (Icc 1 R).filter (fun u => d ∣ u) =
          (range R.succ).filter fun u => u ≠ 0 ∧ d ∣ u := by
        ext u
        simp only [mem_filter, mem_Icc, mem_range]
        omega
      rw [← sum_filter, sum_const, he, Nat.card_multiples', smul_eq_mul]
      exact Nat.div_mul_le_self _ _
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

theorem sum_freq_abs (R : ℕ) (f : ℕ → ℕ) :
    (∑ m ∈ Slope.freq R, f m.natAbs) = 2 * ∑ u ∈ Icc 1 R, f u := by
  let P := (Icc 1 R).image fun u : ℕ => (u:ℤ)
  let N := (Icc 1 R).image fun u : ℕ => -(u:ℤ)
  have h : Slope.freq R = P ∪ N := by
    ext m
    simp only [Slope.freq, P, N, mem_erase, mem_Icc, mem_union, mem_image]
    constructor
    · intro hm
      by_cases h : 0 < m
      · exact Or.inl ⟨m.natAbs, by omega, by omega⟩
      · exact Or.inr ⟨m.natAbs, by omega, by omega⟩
    · rintro (⟨u, hu, rfl⟩|⟨u, hu, rfl⟩) <;> omega
  have hd : Disjoint P N := by
    apply disjoint_left.mpr
    intro m hp hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    obtain ⟨v,hv,he⟩ := mem_image.mp hn
    have := (mem_Icc.mp hu).1
    omega
  rw [h, sum_union hd]
  dsimp only [P, N]
  have hp : Set.InjOn (fun u : ℕ => (u:ℤ)) (Icc 1 R : Finset ℕ) := by
    intro x _ y _ hx; change (x:ℤ) = (y:ℤ) at hx; exact_mod_cast hx
  have hn : Set.InjOn (fun u : ℕ => -(u:ℤ)) (Icc 1 R : Finset ℕ) := by
    intro x _ y _ hx; exact_mod_cast neg_inj.mp hx
  rw [sum_image hp, sum_image hn]
  simp only [Int.natAbs_neg, Int.natAbs_natCast, two_mul]

theorem sum_sqrt_gcd (c R : ℕ) (hc : 0 < c) :
    (∑ m ∈ Slope.freq R, Real.sqrt (c.gcd m.natAbs : ℝ)) ≤
      2 * (R:ℝ) * c.divisors.card := by
  have h : (∑ m ∈ Slope.freq R, c.gcd m.natAbs) ≤ 2*R*c.divisors.card := by
    rw [sum_freq_abs R (c.gcd), mul_assoc]
    exact Nat.mul_le_mul_left _ (sum_gcd _ _ hc)
  refine le_trans (b := ∑ m ∈ Slope.freq R, (c.gcd m.natAbs:ℝ)) (sum_le_sum ?_) ?_
  · intro m _
    have h₁ : (1:ℝ) ≤ c.gcd m.natAbs := by
      exact_mod_cast Nat.gcd_pos_of_pos_left m.natAbs hc
    exact Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ h₁ (by decide)⟩
  · exact_mod_cast h

end Tri

end
