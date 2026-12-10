import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.KcTargetThm12Asymptotic.Defs

/-!
Primes in arithmetic progressions on intervals, from the verified estimate under the
Riemann hypothesis for Dirichlet L-functions, which the pinned library proves.
-/

namespace KcThm12

open Finset

/-- The verified estimate for the von Mangoldt function in a reduced residue class, with the
hypothesis on the zeros discharged by the pinned library. -/
theorem primeAP_psi : ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
    |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 :=
  Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re

/-- The von Mangoldt function over the non-primes up to `X`, from the comparison of the two
Chebyshev functions in Mathlib (`Chebyshev.psi_sub_theta_le`). The same bound for the range
`Finset.range (n + 1)` is `psiNat_sub_thetaNat_bound` of the verified module
`KcOmegaTargetMobiusRate.MertensPnt`. -/
theorem primeAP_nonprime_sum (X : ℕ) (hX : 2 ≤ X) :
    ∑ v ∈ (Finset.Icc 1 X).filter (fun v => ¬ v.Prime), ArithmeticFunction.vonMangoldt v ≤
      4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have h1 := Chebyshev.psi_sub_theta_le hX1
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h1
  have hs : 0 ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hX1)
  refine le_trans (le_of_eq ?_) (le_trans h1 (by linarith))
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext v
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hv1, hv2⟩, hv3⟩
    exact ⟨⟨by omega, hv2⟩, hv3⟩
  · rintro ⟨⟨hv1, hv2⟩, hv3⟩
    exact ⟨⟨by omega, hv2⟩, hv3⟩

/-- In a residue class, the primes carry the von Mangoldt sum up to the proper prime powers. -/
theorem primeAP_psi_theta (M r x : ℕ) (hx : 2 ≤ x) :
    0 ≤ (∑ k ∈ (Finset.range (x + 1)).filter (fun k => k % M = r % M),
          ArithmeticFunction.vonMangoldt k) -
        ∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % M = r % M),
          Real.log (q : ℝ) ∧
    (∑ k ∈ (Finset.range (x + 1)).filter (fun k => k % M = r % M),
          ArithmeticFunction.vonMangoldt k) -
        ∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % M = r % M),
          Real.log (q : ℝ) ≤
      4 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((Finset.range (x + 1)).filter (fun k => k % M = r % M)) Nat.Prime
    (fun k => ArithmeticFunction.vonMangoldt k)
  have hprime : ∑ k ∈ ((Finset.range (x + 1)).filter (fun k => k % M = r % M)).filter Nat.Prime,
      ArithmeticFunction.vonMangoldt k =
      ∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % M = r % M),
        Real.log (q : ℝ) := by
    refine Finset.sum_congr ?_ ?_
    · ext k
      simp only [Finset.mem_filter]
      tauto
    · intro q hq
      exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hq).2.1
  have hnn : 0 ≤ ∑ k ∈ ((Finset.range (x + 1)).filter (fun k => k % M = r % M)).filter
      (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k :=
    Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hle : ∑ k ∈ ((Finset.range (x + 1)).filter (fun k => k % M = r % M)).filter
      (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k ≤
      ∑ v ∈ (Finset.Icc 1 x).filter (fun v => ¬ v.Prime), ArithmeticFunction.vonMangoldt v := by
    have hsub : ((Finset.range (x + 1)).filter (fun k => k % M = r % M)).filter
        (fun k => ¬ k.Prime) ⊆ insert 0 ((Finset.Icc 1 x).filter (fun v => ¬ v.Prime)) := by
      intro k hk
      obtain ⟨hk1, hk3⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk2, -⟩ := Finset.mem_filter.mp hk1
      have hkx := Finset.mem_range.mp hk2
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exact Finset.mem_insert.mpr (Or.inl h0)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨h0, by omega⟩, hk3⟩))
    have h0 : (0 : ℕ) ∉ (Finset.Icc 1 x).filter (fun v => ¬ v.Prime) := by
      intro h
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
      omega
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)) (le_of_eq ?_)
    rw [Finset.sum_insert h0, ArithmeticFunction.map_zero, zero_add]
  have hB := primeAP_nonprime_sum x hx
  constructor <;> linarith

/-- A sum over an interval as a difference of two initial-segment sums. -/
theorem primeAP_Icc_split (f : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P] (n₁ m : ℕ)
    (h : n₁ ≤ m + 1) :
    ∑ q ∈ (Finset.Icc n₁ m).filter P, f q =
      ∑ q ∈ (Finset.range (m + 1)).filter P, f q - ∑ q ∈ (Finset.range n₁).filter P, f q := by
  have hIcc : Finset.Icc n₁ m = Finset.Ico n₁ (m + 1) := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have h3 := Finset.sum_range_add_sum_Ico (fun q => if P q then f q else 0) h
  rw [hIcc]
  simp only [Finset.sum_filter]
  linarith

/-- The arithmetic of the error terms: with `s = √X`, `l = log X`, `a = √x`, `lx = log x` and
`lg = log (2 M x)`. -/
theorem primeAP_arith (C₀ s l a lx lg : ℝ) (hC₀ : 0 ≤ C₀) (hs1 : 1 ≤ s) (hl : 1 / 2 ≤ l)
    (ha : a ≤ s) (hlx0 : 0 ≤ lx) (hlx : lx ≤ l) (hlg0 : 0 ≤ lg) (hlg : lg ≤ 3 * l) :
    C₀ * a * lg ^ 2 + 4 * a * lx + 2 ≤ (9 * C₀ + 16) * s * l ^ 2 := by
  have hl0 : 0 ≤ l := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h1 : a * lg ^ 2 ≤ s * (3 * l) ^ 2 :=
    mul_le_mul ha (pow_le_pow_left₀ hlg0 hlg 2) (pow_nonneg hlg0 2) hs0
  have h2 : a * lx ≤ s * l := mul_le_mul ha hlx hlx0 hs0
  have h3 : 0 ≤ s * l * (2 * l - 1) := mul_nonneg (mul_nonneg hs0 hl0) (by linarith)
  have h4 : 0 ≤ (s - 1) * l ^ 2 := mul_nonneg (by linarith) (sq_nonneg l)
  have h5 : 0 ≤ (l - 1 / 2) * (l + 1 / 2) := mul_nonneg (by linarith) (by linarith)
  have h6 : C₀ * (a * lg ^ 2) ≤ C₀ * (s * (3 * l) ^ 2) := mul_le_mul_of_nonneg_left h1 hC₀
  linarith

/-- Primes of a reduced residue class below `y`, for every `y ≤ X + 1`, with a constant that
does not depend on the modulus `M ≤ X`. -/
theorem primeAP_theta_initial : ∃ C : ℝ, 0 < C ∧ ∀ (M r y X : ℕ), 0 < M → Nat.Coprime r M →
    y ≤ X + 1 → M ≤ X → 2 ≤ X →
    |(∑ q ∈ (Finset.range y).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ)) -
        (y : ℝ) / (Nat.totient M : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C₀, hC₀, hψ⟩ := primeAP_psi
  refine ⟨9 * C₀ + 16, by positivity, ?_⟩
  intro M r y X hM hr hy hMX hX
  have hXr : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hs1 : 1 ≤ Real.sqrt (X : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hl2 : (1 : ℝ) / 2 ≤ Real.log (X : ℝ) := by
    have h2 : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) hXr
    have h3 := Real.log_two_gt_d9
    linarith
  have hφn : 1 ≤ Nat.totient M := by
    have h := Nat.totient_pos.mpr hM
    omega
  have hφ : (1 : ℝ) ≤ (Nat.totient M : ℝ) := by exact_mod_cast hφn
  have hφ0 : (0 : ℝ) < (Nat.totient M : ℝ) := by linarith
  have hsmall : (2 : ℝ) ≤ (9 * C₀ + 16) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 2 := by
    have h := primeAP_arith C₀ (Real.sqrt (X : ℝ)) (Real.log (X : ℝ)) 0 0 0 hC₀.le hs1 hl2
      (by linarith) le_rfl (by linarith) le_rfl (by linarith)
    linarith
  rcases Nat.eq_zero_or_pos y with hy0 | hy0
  · subst hy0
    simp only [Finset.range_zero, Finset.filter_empty, Finset.sum_empty, Nat.cast_zero, zero_div,
      sub_zero, abs_zero]
    linarith
  · obtain ⟨x, rfl⟩ : ∃ x, y = x + 1 := ⟨y - 1, by omega⟩
    have hxX : x ≤ X := by omega
    have hcast : ((x + 1 : ℕ) : ℝ) / (Nat.totient M : ℝ) =
        (x : ℝ) / (Nat.totient M : ℝ) + 1 / (Nat.totient M : ℝ) := by
      push_cast
      ring
    rw [hcast]
    have hinv0 : 0 ≤ 1 / (Nat.totient M : ℝ) := by positivity
    have hinv1 : 1 / (Nat.totient M : ℝ) ≤ 1 := (div_le_one hφ0).mpr hφ
    rcases Nat.lt_or_ge x 2 with hx2 | hx2
    · have hzero : ∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % M = r % M),
          Real.log (q : ℝ) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro q hq
        exfalso
        obtain ⟨hq1, hq2, -⟩ := Finset.mem_filter.mp hq
        have h2 := hq2.two_le
        have h3 := Finset.mem_range.mp hq1
        omega
      have hx0 : 0 ≤ (x : ℝ) / (Nat.totient M : ℝ) := by positivity
      have hx1 : (x : ℝ) / (Nat.totient M : ℝ) ≤ 1 := by
        rw [div_le_one hφ0]
        have h : (x : ℝ) ≤ 1 := by exact_mod_cast (by omega : x ≤ 1)
        linarith
      rw [hzero, abs_le]
      constructor <;> linarith
    · have hxr : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
      have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      have hMX' : (M : ℝ) ≤ (X : ℝ) := by exact_mod_cast hMX
      have hxX' : (x : ℝ) ≤ (X : ℝ) := by exact_mod_cast hxX
      have hX0 : (0 : ℝ) ≤ (X : ℝ) := by linarith
      have h2M : (2 : ℝ) ≤ 2 * (M : ℝ) := by linarith
      have hprod1 : (1 : ℝ) ≤ 2 * (M : ℝ) * (x : ℝ) := by
        have h := mul_le_mul h2M hxr (by norm_num) (by linarith)
        linarith
      have hprod2 : 2 * (M : ℝ) * (x : ℝ) ≤ (X : ℝ) ^ 3 := by
        have h1 : 2 * (M : ℝ) ≤ (X : ℝ) * (X : ℝ) := mul_le_mul hXr hMX' (by linarith) hX0
        have h2 : 2 * (M : ℝ) * (x : ℝ) ≤ (X : ℝ) * (X : ℝ) * (X : ℝ) :=
          mul_le_mul h1 hxX' (by linarith) (mul_nonneg hX0 hX0)
        calc 2 * (M : ℝ) * (x : ℝ) ≤ (X : ℝ) * (X : ℝ) * (X : ℝ) := h2
          _ = (X : ℝ) ^ 3 := by ring
      have hlg0 : 0 ≤ Real.log (2 * (M : ℝ) * (x : ℝ)) := Real.log_nonneg hprod1
      have hlg : Real.log (2 * (M : ℝ) * (x : ℝ)) ≤ 3 * Real.log (X : ℝ) := by
        have h := Real.log_le_log (by linarith) hprod2
        have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
        rw [Real.log_pow, h3] at h
        exact h
      have hlx0 : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
      have hprodnn : 0 ≤ Real.sqrt (x : ℝ) * Real.log (x : ℝ) :=
        mul_nonneg (Real.sqrt_nonneg _) hlx0
      have h1 := hψ M r x hM hr hx2
      obtain ⟨h0, h4⟩ := primeAP_psi_theta M r x hx2
      have hA := primeAP_arith C₀ (Real.sqrt (X : ℝ)) (Real.log (X : ℝ)) (Real.sqrt (x : ℝ))
        (Real.log (x : ℝ)) (Real.log (2 * (M : ℝ) * (x : ℝ))) hC₀.le hs1 hl2
        (Real.sqrt_le_sqrt hxX') hlx0 (Real.log_le_log (by linarith) hxX') hlg0 hlg
      obtain ⟨h1l, h1u⟩ := abs_le.mp h1
      rw [abs_le]
      constructor <;> linarith

/-- The weighted number of primes of an interval in a reduced residue class. -/
theorem theta_ap_interval : ∃ C : ℝ, 0 < C ∧ ∀ (M r n₁ m X : ℕ), 0 < M → Nat.Coprime r M →
    n₁ ≤ m + 1 → m ≤ X → M ≤ X → 2 ≤ X →
    |(∑ q ∈ (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ)) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient M : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C, hC, h⟩ := primeAP_theta_initial
  refine ⟨2 * C, by positivity, ?_⟩
  intro M r n₁ m X hM hr hn hm hMX hX
  have h1 := h M r (m + 1) X hM hr (by omega) hMX hX
  have h2 := h M r n₁ X hM hr (by omega) hMX hX
  have hsplit := primeAP_Icc_split (fun q : ℕ => Real.log (q : ℝ))
    (fun q => q.Prime ∧ q % M = r % M) n₁ m hn
  rw [hsplit, Nat.cast_sub hn, sub_div]
  obtain ⟨h1l, h1u⟩ := abs_le.mp h1
  obtain ⟨h2l, h2u⟩ := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith

/-- The proper prime powers carry little of the von Mangoldt function. -/
theorem vonMangoldt_nonprime_sum (X : ℕ) (hX : 2 ≤ X) :
    ∑ v ∈ (Finset.Icc 1 X).filter (fun v => ¬ v.Prime), ArithmeticFunction.vonMangoldt v ≤
      4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
  primeAP_nonprime_sum X hX

end KcThm12
