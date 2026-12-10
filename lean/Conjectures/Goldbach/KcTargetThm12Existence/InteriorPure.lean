import Conjectures.Goldbach.KcTargetThm12Existence.InteriorBrun
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorArithmetic

/- Adapted from zicanc, KcTargetThm12Asymptotic, verified at d0eb482f7 (Apache-2.0). -/

namespace KcSieveInterior

open Finset KcSieveParameters

variable {ζ : ℝ}

/-- The pure sieve applied to the integers `n` of the interval with `h ∣ N - a n`, with free
truncation parameter `R` and any bound `G` for the sum of the densities. -/
theorem sieveM_apply (N a h n₁ m : ℕ) (hN : N ≠ 0)
    (ha : 1 ≤ a) (hap : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz ζ N)
    (hh : 1 ≤ h) (hhN : Nat.Coprime h N) (hhp : ∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ))
    (hnm : n₁ ≤ m + 1) (ham : a * m ≤ N) (R : ℕ) (G : ℝ)
    (hG : ∑ l ∈ PA ζ N a ∪ N.primeFactors, (1 : ℝ) / (l : ℝ) ≤ G)
    (hGR : 2 * G ≤ (R : ℝ) + 2) :
    |(((Finset.Icc n₁ m).filter (fun n => Nat.Coprime n N ∧ h ∣ N - a * n ∧
          ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n)).card : ℝ) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) * V2 ζ N a| ≤
      3 * (((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ)) * (G ^ (R + 1) / ((R + 1).factorial : ℝ)) +
        (((PA ζ N a ∪ N.primeFactors).card : ℝ) + 1) ^ (R + 1) := by
  have hbrun : |(∑ _n ∈ ((Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n)).filter
          (fun n => (PA ζ N a).filter (fun l => l ∣ N - a * n) ∪
            N.primeFactors.filter (fun l => l ∣ n) = ∅), (1 : ℝ)) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) *
          ∏ l ∈ PA ζ N a ∪ N.primeFactors, (1 - (1 : ℝ) / (l : ℝ))| ≤
      3 * (((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ)) * (G ^ (R + 1) / ((R + 1).factorial : ℝ)) +
        1 * (((PA ζ N a ∪ N.primeFactors).card : ℝ) + 1) ^ (R + 1) :=
    brun_pure ((Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n)) (fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) (PA ζ N a ∪ N.primeFactors)
      (fun n => (PA ζ N a).filter (fun l => l ∣ N - a * n) ∪
        N.primeFactors.filter (fun l => l ∣ n))
      (fun n _ => Finset.union_subset_union (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
      (fun l => (1 : ℝ) / (l : ℝ)) (fun l _ => div_nonneg zero_le_one (Nat.cast_nonneg l))
      (((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      R 1 zero_le_one
      (fun T hT _ => sieveM_level N a h n₁ m ha hap hh hhN hhp hnm ham T hT) G hG hGR
  have hset : ((Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n)).filter
        (fun n => (PA ζ N a).filter (fun l => l ∣ N - a * n) ∪
          N.primeFactors.filter (fun l => l ∣ n) = ∅) =
      (Finset.Icc n₁ m).filter (fun n => Nat.Coprime n N ∧ h ∣ N - a * n ∧
        ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro n _
    rw [Finset.union_eq_empty, Finset.filter_eq_empty_iff, Finset.filter_eq_empty_iff,
      sieveM_coprime_iff hN n]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun l hl => h3 hl, h1, fun l hl => h2 hl⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, fun l hl => h3 l hl, fun l hl => h1 l hl⟩
  have hprod : ∏ l ∈ PA ζ N a ∪ N.primeFactors, (1 - (1 : ℝ) / (l : ℝ)) = V2 ζ N a := by
    unfold V2
    exact Finset.prod_union (Finset.disjoint_left.mpr
      (fun l h1 h2 => (sieveM_mem_PA h1).2.2.1 (Nat.dvd_of_mem_primeFactors h2)))
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, hset, hprod] at hbrun
  exact hbrun


/-- The pure interval sieve, now for any fixed `0 < ζ < 1`. The local
statement uses the common numerical estimates, so its threshold is independent
of the multiplier and the interval. -/
theorem sieveM_main {ν A : ℝ} (N a h n₁ m : ℕ) (E : Estimates ζ ν A N)
    (ha : 1 ≤ a) (hap : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz ζ N)
    (hh : 1 ≤ h) (hhN : Nat.Coprime h N) (hhp : ∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ))
    (hnm : n₁ ≤ m + 1) (ham : a * m ≤ N) :
    |(((Finset.Icc n₁ m).filter (fun n => Nat.Coprime n N ∧ h ∣ N - a * n ∧
          ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n)).card : ℝ) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) * V2 ζ N a| ≤
      ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) *
          Real.exp (-depth ζ (Real.log (N : ℝ))) + (N : ℝ) ^ ν := by
  have hN : N ≠ 0 := by have := E.large; omega
  let L := Real.log (N : ℝ)
  let R := rank ζ L
  let G := depth ζ L
  let X := ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ)
  have hcardP := sieveM_card_P_le N a hN (ζ := ζ)
  have hG : ∑ p ∈ PA ζ N a ∪ N.primeFactors, (1 : ℝ) / (p : ℝ) ≤ G := by
    apply E.pure_density
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨hp, -, -, hple⟩ := sieveM_mem_PA hp
      exact ⟨hp, by exact_mod_cast hple.trans E.cutoff_le_N⟩
    · exact ⟨Nat.prime_of_mem_primeFactors hp,
        Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.dvd_of_mem_primeFactors hp)⟩
  have hR : 2 * G ≤ (R : ℝ) + 2 := by
    have hG0 : 0 ≤ G := Real.rpow_nonneg (zero_le_one.trans E.log_large) _
    have h := E.rank_lower
    change 16 * G ≤ (R : ℝ) at h
    linarith
  have hcount := E.subset_cost_of_le (K := ((PA ζ N a ∪ N.primeFactors).card : ℝ) + 1)
    (by positivity) (by dsimp [zz] at hcardP; linarith)
  refine (sieveM_apply N a h n₁ m hN ha hap hh hhN hhp hnm ham R G hG hR).trans ?_
  calc
    _ = X * (3 * (G ^ (R + 1) / ((R + 1).factorial : ℝ))) +
        (((PA ζ N a ∪ N.primeFactors).card : ℝ) + 1) ^ (R + 1) := by
      dsimp [X]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left E.factorial_tail (by dsimp [X]; positivity)) hcount

theorem eventually_sieveM (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) {ν : ℝ} (hν : 0 < ν) (A : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a h n₁ m : ℕ,
      1 ≤ a → (∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz ζ N) →
      1 ≤ h → Nat.Coprime h N → (∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ)) →
      n₁ ≤ m + 1 → a * m ≤ N →
      |(((Finset.Icc n₁ m).filter (fun n => Nat.Coprime n N ∧ h ∣ N - a * n ∧
          ∀ l ∈ PA ζ N a, ¬ l ∣ N - a * n)).card : ℝ) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) * V2 ζ N a| ≤
      ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) * (Real.log (N : ℝ)) ^ (-A) + (N : ℝ) ^ ν := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (eventually_estimates hζ₀ hζ₁ hν A)
  refine ⟨N₀, fun N hN a h n₁ m ha hap hh hhN hhp hnm ham => ?_⟩
  let E := hN₀ N hN
  exact (sieveM_main N a h n₁ m E ha hap hh hhN hhp hnm ham).trans
    (add_le_add (mul_le_mul_of_nonneg_left E.logarithmic_tail (by positivity)) le_rfl)

end KcSieveInterior
