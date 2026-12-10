import Mathlib

namespace QuadraticFieldsChenCommonSupportAux

private lemma squarefree_prod_primeFactors {n : ℕ} (hsqf : Squarefree n) :
    (∏ q ∈ n.primeFactors, q) = n := by
  have hne0 : n ≠ 0 := hsqf.ne_zero
  have hfac : (∏ q ∈ n.primeFactors, q ^ n.factorization q) = n :=
    (Nat.prod_primeFactors_pow_factorization hne0).symm
  have h1 : ∀ q ∈ n.primeFactors, q ^ (n.factorization q) = q := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    have hge1 : 1 ≤ n.factorization q := by
      have := (hqp.dvd_iff_one_le_factorization hne0).mp hq_dvd
      exact this
    have hle1 : n.factorization q ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ n.factorization q := by omega
      have hsq : q ^ 2 ∣ n := (hqp.pow_dvd_iff_le_factorization hne0).mpr hge2
      have hmul : q * q ∣ n := by rwa [sq] at hsq
      have hunit : IsUnit q := hsqf q hmul
      exact hqp.ne_one (Nat.isUnit_iff.mp hunit)
    have heq1 : n.factorization q = 1 := by omega
    rw [heq1, pow_one]
  rw [Finset.prod_congr rfl h1] at hfac
  exact hfac

private lemma window_card_le_support (X M : ℕ) (hM : 0 < M) :
    let W := (Finset.range (X + 1)).filter (fun p =>
      p.Prime ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length = 2)
    (∀ p ∈ W, ∀ q ∈ (p + 2).primeFactors, q ∣ M) →
    W.card ≤ 2 ^ M.primeFactors.card - 1 := by
  classical
  intro W hcov
  have hmaps : Set.MapsTo (fun p => (p + 2).primeFactors) (W : Set ℕ)
      ((M.primeFactors.powerset.erase ∅ : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_powerset]
    have hpf := Finset.mem_filter.mp hp
    have hpPrime : p.Prime := hpf.2.1
    have hne_empty : (p + 2).primeFactors ≠ ∅ := by
      intro hemp
      have h2ge : 4 ≤ p + 2 := by have := hpPrime.two_le; omega
      have hsqf : Squarefree (p + 2) := hpf.2.2.1
      have hprod := squarefree_prod_primeFactors hsqf
      rw [hemp, Finset.prod_empty] at hprod
      omega
    refine ⟨hne_empty, fun q hq => ?_⟩
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hcov p hp q hq, hM.ne'⟩
  have hinj : Set.InjOn (fun p => (p + 2).primeFactors) (W : Set ℕ) := by
    intro p1 hp1 p2 hp2 heq
    have hsqf1 : Squarefree (p1 + 2) := (Finset.mem_filter.mp hp1).2.2.1
    have hsqf2 : Squarefree (p2 + 2) := (Finset.mem_filter.mp hp2).2.2.1
    have h1 := squarefree_prod_primeFactors hsqf1
    have h2 := squarefree_prod_primeFactors hsqf2
    dsimp only at heq
    rw [heq] at h1
    omega
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  have herase : (M.primeFactors.powerset.erase ∅).card = 2 ^ M.primeFactors.card - 1 := by
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]
  rwa [herase] at hcard

end QuadraticFieldsChenCommonSupportAux

open QuadraticFieldsChenCommonSupportAux

theorem Conjectures.TwinPrimes.QuadraticFieldsChenCommonSupport :
(
  by
    classical
    exact
      ∀ X M : ℕ, 0 < M →
        let W := (Finset.range (X+1)).filter (fun p =>
          p.Prime ∧ Squarefree (p+2) ∧ (p+2).primeFactorsList.length = 2)
        (∀ p ∈ W, ∀ q ∈ (p+2).primeFactors, q ∣ M) →
        W.card ≤ 2 ^ M.primeFactors.card - 1
) ∧ (
  (
    letI := Classical.propDecidable;
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ x : ℕ, 4600 ≤ Real.log (x : ℝ) → (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (((Finset.range (x + 1)).filter fun p => p.Prime ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2).card : ℝ)
  ) → (
    (
      (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0)
    ) → (
      by
        classical
        exact
          (∃ B : ℕ, ∀ p : ℕ, B < p → p.Prime → ¬ (p+2).Prime) →
          ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ M : ℕ, 0 < M →
            (∀ p ∈ Finset.range (X+1), p.Prime → Squarefree (p+2) →
              (p+2).primeFactorsList.length = 2 → ∀ q ∈ (p+2).primeFactors, q ∣ M) →
            (X : ℝ) / (500 * Real.log (X : ℝ)^2) ≤
              ((2 ^ M.primeFactors.card - 1 : ℕ) : ℝ)
    )
  )
) := by
  classical
  refine ⟨?_, ?_⟩
  · intro X M hM W hcov
    convert window_card_le_support X M hM (by convert hcov)
  · intro hChen hGRH hFin
    obtain ⟨B, hB⟩ := hFin
    let X₀ : ℕ := max ⌈Real.exp 4600⌉₊ ((8000 * (B + 1)) ^ 2 + 16)
    refine ⟨X₀, fun X hX M hM hcov => ?_⟩
    have hX_exp : ⌈Real.exp 4600⌉₊ ≤ X := le_trans (le_max_left _ _) hX
    have hX_B : (8000 * (B + 1)) ^ 2 + 16 ≤ X := le_trans (le_max_right _ _) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hlog4600 : (4600 : ℝ) ≤ Real.log (X : ℝ) := by
      have h1 : Real.exp 4600 ≤ (X : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hX_exp)
      have h2 := Real.log_le_log (Real.exp_pos 4600) h1
      rwa [Real.log_exp] at h2
    have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
    have hlog_le : Real.log (X : ℝ) ≤ 4 * (X : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (X : ℝ) ^ (1 / 4 : ℝ) by positivity)
      rw [Real.log_rpow hX_pos] at h1
      linarith
    have hlog_sq_le : Real.log (X : ℝ) ^ 2 ≤ 16 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : Real.log (X : ℝ) ^ 2 ≤ (4 * (X : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlog_pos.le hlog_le 2
      have h2 : ((X : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = (X : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
        norm_num
      rw [mul_pow, h2] at h1
      linarith
    have hB_le_sqrt : 8000 * ((B + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (8000 * ((B + 1 : ℕ) : ℝ)) ^ (2 : ℕ) ≤ (X : ℝ) := by
        have : (8000 * (B + 1)) ^ 2 ≤ X := by omega
        exact_mod_cast this
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
      norm_num at h2
      simpa [Real.rpow_one] using h2
    have hhalf_sq : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hX_pos]
      norm_num
    have hB_bound : ((B + 1 : ℕ) : ℝ) ≤ (X : ℝ) / (500 * Real.log (X : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : ((B + 1 : ℕ) : ℝ) * (500 * Real.log (X : ℝ) ^ 2) ≤
          ((B + 1 : ℕ) : ℝ) * (500 * (16 * (X : ℝ) ^ (1 / 2 : ℝ))) := by
        gcongr
      have h2 : ((B + 1 : ℕ) : ℝ) * (500 * (16 * (X : ℝ) ^ (1 / 2 : ℝ))) =
          (8000 * ((B + 1 : ℕ) : ℝ)) * (X : ℝ) ^ (1 / 2 : ℝ) := by ring
      have h3 : (8000 * ((B + 1 : ℕ) : ℝ)) * (X : ℝ) ^ (1 / 2 : ℝ) ≤
          (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hB_le_sqrt (by positivity)
      linarith
    let S_le2 := (Finset.range (X + 1)).filter
      (fun p => p.Prime ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2)
    let S_eq2 := (Finset.range (X + 1)).filter
      (fun p => p.Prime ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length = 2)
    have hChenX : (1 / 250 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ (S_le2.card : ℝ) := by
      convert hChen hGRH X hlog4600
    have hsub : S_le2 ⊆ S_eq2 ∪ Finset.range (B + 1) := by
      intro p hp
      obtain ⟨hpR, hpPrime, hpSqf, hpLen⟩ := Finset.mem_filter.mp hp
      have hne0 : p + 2 ≠ 0 := by omega
      have hp2_ge4 : 4 ≤ p + 2 := by have := hpPrime.two_le; omega
      have hlen_pos : 1 ≤ (p + 2).primeFactorsList.length := by
        by_contra h0
        have hnil : (p + 2).primeFactorsList = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hprod := Nat.prod_primeFactorsList hne0
        rw [hnil, List.prod_nil] at hprod
        omega
      rw [Finset.mem_union]
      by_cases hlen2 : (p + 2).primeFactorsList.length = 2
      · left
        exact Finset.mem_filter.mpr ⟨hpR, hpPrime, hpSqf, hlen2⟩
      · right
        have hlen1 : (p + 2).primeFactorsList.length = 1 := by omega
        obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp hlen1
        have hprod := Nat.prod_primeFactorsList hne0
        rw [hq, List.prod_singleton] at hprod
        have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hq]; simp)
        have hp2_prime : (p + 2).Prime := hprod ▸ hqp
        have hleB : p ≤ B := by
          by_contra hgt
          exact hB p (by omega) hpPrime hp2_prime
        exact Finset.mem_range.mpr (by omega)
    have hcard_le : S_le2.card ≤ S_eq2.card + (B + 1) := by
      calc S_le2.card ≤ (S_eq2 ∪ Finset.range (B + 1)).card := Finset.card_le_card hsub
        _ ≤ S_eq2.card + (Finset.range (B + 1)).card := Finset.card_union_le _ _
        _ = S_eq2.card + (B + 1) := by rw [Finset.card_range]
    have hcardR : (S_le2.card : ℝ) ≤ (S_eq2.card : ℝ) + ((B + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
    have heq_div : (1 / 250 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ^ 2 =
        2 * ((X : ℝ) / (500 * Real.log (X : ℝ) ^ 2)) := by ring
    have hfloor : (X : ℝ) / (500 * Real.log (X : ℝ) ^ 2) ≤ (S_eq2.card : ℝ) := by linarith
    have hcap : S_eq2.card ≤ 2 ^ M.primeFactors.card - 1 := by
      refine window_card_le_support X M hM fun p hp q hq => ?_
      obtain ⟨hpR, hpP, hpS, hpL⟩ := Finset.mem_filter.mp hp
      exact hcov p hpR hpP hpS hpL q hq
    exact hfloor.trans (by exact_mod_cast hcap)
