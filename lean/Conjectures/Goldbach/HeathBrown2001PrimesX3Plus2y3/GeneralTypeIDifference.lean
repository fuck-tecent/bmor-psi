import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicFactorizationBridge
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.HarmanSieveCubic

/-!
# Module 7H: General-Modulus Type I Comparison Difference and Power-Saving Asymptotics

This module extends Module 7D's smooth-modulus Type I cancellation (d | Q) to ALL
squarefree moduli d >= 1 and integrates HarmanSieveCubic's power-saving asymptotic engine:

1. Exact general-modulus reduction:
     smoothCompTypeISum X Q d = smoothCompTypeISum (X / (d / gcd d Q)) Q (gcd d Q)
   for every squarefree d and Q >= 1.
2. Explicit general-modulus main-term discrepancy typeIMainDiscrepancy Q d, vanishing
   identically whenever d | Q, with pointwise and summed error bounds over ALL squarefree
   moduli d in [1, D].
3. Power-saving o(N^2) theorem: for any fixed Y and modulus cutoff D(N) <= N^(1 - alpha)
   (alpha > 0), the summed Type I comparison error divided by N^2 tends to 0 as N -> infinity.
-/

namespace HeathBrown2001

open Filter Topology

/-! ## Section 1: Exact General-Modulus Reduction for smoothCompTypeISum -/

/-- If Q is coprime to b, then gcd(Q, a * b) = gcd(Q, a). -/
lemma gcd_mul_eq_of_coprime {Q a b : ℕ} (hcop : Nat.Coprime Q b) :
    Nat.gcd Q (a * b) = Nat.gcd Q a := by
  refine Nat.dvd_antisymm ?_ ?_
  · have h1 : Nat.gcd Q (a * b) ∣ Q := Nat.gcd_dvd_left Q (a * b)
    have h2 : Nat.gcd Q (a * b) ∣ a * b := Nat.gcd_dvd_right Q (a * b)
    have hcop' : Nat.Coprime (Nat.gcd Q (a * b)) b := hcop.coprime_dvd_left h1
    have h3 : Nat.gcd Q (a * b) ∣ a := hcop'.dvd_of_dvd_mul_right h2
    exact Nat.dvd_gcd h1 h3
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left Q a) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right Q a) b)

/-- For any squarefree d and any Q, the rough part d / gcd(d, Q) is coprime to Q. -/
lemma coprime_div_gcd_of_squarefree {Q d : ℕ} (hd : Squarefree d) :
    Nat.Coprime Q (d / Nat.gcd d Q) := by
  by_contra hnot
  set g : ℕ := Nat.gcd Q (d / Nat.gcd d Q)
  have hg_ne1 : g ≠ 1 := hnot
  have hg_pos : 0 < g := by
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
    have hdiv_pos : 0 < d / Nat.gcd d Q :=
      Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left d Q))
        (Nat.gcd_pos_of_pos_left Q hd_pos)
    exact Nat.gcd_pos_of_pos_right Q hdiv_pos
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg_ne1
  have hpQ : p ∣ Q := dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hp_div : p ∣ d / Nat.gcd d Q := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hpd : p ∣ d := dvd_trans hp_div (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d Q))
  have hp_gcd : p ∣ Nat.gcd d Q := Nat.dvd_gcd hpd hpQ
  have hpp : p * p ∣ d := by
    have hmul : Nat.gcd d Q * (d / Nat.gcd d Q) = d :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left d Q)
    rw [← hmul]
    exact mul_dvd_mul hp_gcd hp_div
  have hunit : IsUnit p := hd p hpp
  exact hp.ne_one (Nat.isUnit_iff.mp hunit)

/-- Exact general-modulus reduction for smoothCompTypeISum:
    for Q >= 1 and squarefree d, writing d₁ = gcd(d, Q) and d₂ = d / d₁,
      smoothCompTypeISum X Q d = smoothCompTypeISum (X / d₂) Q d₁. -/
theorem smoothCompTypeISum_eq_gcd_div (X Q d : ℕ) (hQ : 1 ≤ Q) (hd : Squarefree d) :
    smoothCompTypeISum X Q d =
      smoothCompTypeISum (X / (d / Nat.gcd d Q)) Q (Nat.gcd d Q) := by
  set d₁ : ℕ := Nat.gcd d Q
  set d₂ : ℕ := d / d₁
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd.ne_zero
  have hd₁_pos : 1 ≤ d₁ := Nat.gcd_pos_of_pos_left Q hd_pos
  have hd₁_dvd : d₁ ∣ d := Nat.gcd_dvd_left d Q
  have hd_eq : d₁ * d₂ = d := Nat.mul_div_cancel' hd₁_dvd
  have hcop : Nat.Coprime Q d₂ := coprime_div_gcd_of_squarefree hd
  rw [smoothCompTypeISum_eq_sum_div X Q d hQ hd_pos,
      smoothCompTypeISum_eq_sum_div (X / d₂) Q d₁ hQ hd₁_pos]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hrQ : r ∣ Q := (Nat.mem_divisors.mp hr).1
  have hcop_r : Nat.Coprime r d₂ := hcop.coprime_dvd_left hrQ
  have hcop_d1 : Nat.Coprime d₁ d₂ := hcop.coprime_dvd_left (Nat.gcd_dvd_right d Q)
  have hcop_lcm : Nat.Coprime (Nat.lcm d₁ r) d₂ := by
    have h1 : Nat.Coprime (d₁ * r) d₂ := hcop_d1.mul_left hcop_r
    exact h1.coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right d₁ r) (dvd_mul_left r d₁))
  have hlcm_eq : Nat.lcm d r = d₂ * Nat.lcm d₁ r := by
    refine Nat.dvd_antisymm ?_ ?_
    · refine Nat.lcm_dvd ?_ ?_
      · rw [← hd_eq, mul_comm d₁ d₂]
        exact mul_dvd_mul_left d₂ (Nat.dvd_lcm_left d₁ r)
      · exact dvd_mul_of_dvd_right (Nat.dvd_lcm_right d₁ r) d₂
    · have hd2_dvd : d₂ ∣ Nat.lcm d r :=
        dvd_trans (by rw [← hd_eq]; exact dvd_mul_left d₂ d₁) (Nat.dvd_lcm_left d r)
      have hlcm1_dvd : Nat.lcm d₁ r ∣ Nat.lcm d r :=
        Nat.lcm_dvd (dvd_trans hd₁_dvd (Nat.dvd_lcm_left d r)) (Nat.dvd_lcm_right d r)
      exact hcop_lcm.symm.mul_dvd_of_dvd_of_dvd hd2_dvd hlcm1_dvd
  rw [hlcm_eq, Nat.div_div_eq_div_mul]

lemma typeIDensity_one : typeIDensity 1 = 1 := by
  unfold typeIDensity
  simp only [Nat.primeFactors_one, Finset.prod_empty, mul_one, rhoCubic]
  norm_cast

/-- Bound typeIDensity d <= 1 for all squarefree d >= 1. -/
lemma typeIDensity_le_one {d : ℕ} (hd : Squarefree d) : typeIDensity d ≤ 1 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd.ne_zero
    by_cases hd1 : d = 1
    · subst hd1; rw [typeIDensity_one]
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      set m : ℕ := d / p
      have hdm : p * m = d := Nat.mul_div_cancel' hpd
      have hm_lt : m < d := Nat.div_lt_self hd_pos hp.one_lt
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hd_pos hpd) hp.pos
      have hm_sq : Squarefree m := hd.squarefree_of_dvd (by rw [← hdm]; exact dvd_mul_left m p)
      have hcop : Nat.Coprime p m := by
        rw [hp.coprime_iff_not_dvd]
        intro hpm
        have hpp : p * p ∣ d := by rw [← hdm]; exact mul_dvd_mul_left p hpm
        exact hp.ne_one (Nat.isUnit_iff.mp (hd p hpp))
      rw [← hdm, typeIDensity_mul_of_coprime hp.ne_zero (by omega) hcop]
      have h1 : typeIDensity p ≤ 1 := (typeIDensity_prime_lt_one hp).le
      have h2 : typeIDensity m ≤ 1 := ih m hm_lt hm_sq
      have h1nn : 0 ≤ typeIDensity p := typeIDensity_nonneg p
      have h2nn : 0 ≤ typeIDensity m := typeIDensity_nonneg m
      nlinarith

/-- General-modulus asymptotic for smoothCompTypeISum X Q d over ANY squarefree d >= 1. -/
theorem abs_smoothCompTypeISum_general_le {X Q d : ℕ} (hQ : Squarefree Q) (hd : Squarefree d) :
    |smoothCompTypeISum X Q d -
      ((X : ℝ) / ((d / Nat.gcd d Q : ℕ) : ℝ)) *
        (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity (Nat.gcd d Q)| ≤
      (5 : ℝ) ^ Q.primeFactors.card +
        (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity (Nat.gcd d Q) := by
  set d₁ : ℕ := Nat.gcd d Q
  set d₂ : ℕ := d / d₁
  have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero hQ.ne_zero
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd.ne_zero
  have hd₁_dvd_Q : d₁ ∣ Q := Nat.gcd_dvd_right d Q
  have hd₂_pos : 1 ≤ d₂ :=
    Nat.div_pos (Nat.le_of_dvd hd1 (Nat.gcd_dvd_left d Q)) (Nat.gcd_pos_of_pos_left Q hd1)
  have hd₂R_pos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast hd₂_pos
  rw [smoothCompTypeISum_eq_gcd_div X Q d hQ1 hd]
  have hmain := abs_smoothCompTypeISum_sub_main_le (X := X / d₂) hQ hd₁_dvd_Q
  set C : ℝ := (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d₁
  have hC_nn : 0 ≤ C :=
    mul_nonneg (Finset.prod_nonneg (fun p _ => (compEulerFactor_pos p).le))
      (typeIDensity_nonneg d₁)
  -- |((X / d₂ : ℕ) : ℝ) - (X : ℝ) / (d₂ : ℝ)| <= 1
  have hfloor_err : |((X / d₂ : ℕ) : ℝ) - (X : ℝ) / (d₂ : ℝ)| ≤ 1 := by
    have hmod : (X : ℝ) = ((X / d₂ : ℕ) : ℝ) * (d₂ : ℝ) + ((X % d₂ : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod X d₂).symm.trans (by ring)
    have hrem_nn : (0 : ℝ) ≤ ((X % d₂ : ℕ) : ℝ) := Nat.cast_nonneg _
    have hrem_lt : ((X % d₂ : ℕ) : ℝ) < (d₂ : ℝ) := by
      exact_mod_cast Nat.mod_lt X hd₂_pos
    have hdiff : ((X / d₂ : ℕ) : ℝ) - (X : ℝ) / (d₂ : ℝ) = -(((X % d₂ : ℕ) : ℝ) / (d₂ : ℝ)) := by
      field_simp [hd₂R_pos.ne']
      linarith
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg hrem_nn hd₂R_pos.le)]
    exact (div_le_one hd₂R_pos).mpr hrem_lt.le
  have hsplit : smoothCompTypeISum (X / d₂) Q d₁ - ((X : ℝ) / (d₂ : ℝ)) * C =
      (smoothCompTypeISum (X / d₂) Q d₁ - ((X / d₂ : ℕ) : ℝ) * C) +
      (((X / d₂ : ℕ) : ℝ) - (X : ℝ) / (d₂ : ℝ)) * C := by ring
  have hgoal_rew : ((X : ℝ) / (d₂ : ℝ)) *
      (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d₁ =
      ((X : ℝ) / (d₂ : ℝ)) * C := by dsimp [C]; ring
  have hmain' : |smoothCompTypeISum (X / d₂) Q d₁ - ((X / d₂ : ℕ) : ℝ) * C| ≤
      (5 : ℝ) ^ Q.primeFactors.card := by
    simpa [C, mul_assoc] using hmain
  rw [hgoal_rew, hsplit]
  calc |(smoothCompTypeISum (X / d₂) Q d₁ - ((X / d₂ : ℕ) : ℝ) * C) +
          (((X / d₂ : ℕ) : ℝ) - (X : ℝ) / (d₂ : ℝ)) * C|
      ≤ |smoothCompTypeISum (X / d₂) Q d₁ - ((X / d₂ : ℕ) : ℝ) * C| +
          |(((X / d₂ : ℕ) : ℝ) - (X : ℝ) / (d₂ : ℝ)) * C| := abs_add_le _ _
    _ = |smoothCompTypeISum (X / d₂) Q d₁ - ((X / d₂ : ℕ) : ℝ) * C| +
          |((X / d₂ : ℕ) : ℝ) - (X : ℝ) / (d₂ : ℝ)| * C := by
        rw [abs_mul, abs_of_nonneg hC_nn]
    _ ≤ (5 : ℝ) ^ Q.primeFactors.card + 1 * C := by
        have := mul_le_mul_of_nonneg_right hfloor_err hC_nn
        linarith
    _ = (5 : ℝ) ^ Q.primeFactors.card + C := by ring

/-! ## Section 2: General-Modulus Type I Main-Term Discrepancy and Summed Error Bound -/

/-- The general-modulus Type I main-term discrepancy between cubicRepCount N and
    compScale N X Q * smoothCompWeight Q at modulus d. Vanishes identically when d | Q. -/
noncomputable def typeIMainDiscrepancy (Q d : ℕ) : ℝ :=
  coprimeLatticeDensity 1 * typeIDensity (Nat.gcd d Q) *
    (typeIDensity (d / Nat.gcd d Q) - 1 / ((d / Nat.gcd d Q : ℕ) : ℝ))

/-- The discrepancy vanishes identically for every smooth modulus d | Q. -/
theorem typeIMainDiscrepancy_eq_zero_of_dvd {Q d : ℕ} (hd : 1 ≤ d) (hdQ : d ∣ Q) :
    typeIMainDiscrepancy Q d = 0 := by
  unfold typeIMainDiscrepancy
  have hgcd : Nat.gcd d Q = d := Nat.gcd_eq_left hdQ
  rw [hgcd, Nat.div_self hd, typeIDensity_one]
  norm_num

/-- Per-modulus general Type I difference bound for ALL squarefree d >= 1. -/
theorem abs_typeI_diff_general_le {N X Q d : ℕ} (hN : 1 ≤ N) (hX : 1 ≤ X)
    (hQ : Squarefree Q) (hd : Squarefree d) :
    |((coprimeCubicDivSet N d).card : ℝ) - compScale N X Q * smoothCompTypeISum X Q d -
        typeIMainDiscrepancy Q d * (N : ℝ) ^ 2| ≤
      3 * (rhoCubic d : ℝ) * (N : ℝ) * (Real.log (N : ℝ) + 2) +
        compScale N X Q * ((5 : ℝ) ^ Q.primeFactors.card +
          ∏ p ∈ Q.primeFactors, compEulerFactor p) := by
  set d₁ : ℕ := Nat.gcd d Q
  set d₂ : ℕ := d / d₁
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd.ne_zero
  have hd₁_pos : 1 ≤ d₁ := Nat.gcd_pos_of_pos_left Q hd_pos
  have hd₂_pos : 1 ≤ d₂ := Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left d Q)) hd₁_pos
  have hd_eq : d₁ * d₂ = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d Q)
  have hcop : Nat.Coprime d₁ d₂ :=
    (coprime_div_gcd_of_squarefree (Q := Q) hd).coprime_dvd_left (Nat.gcd_dvd_right d Q)
  have hdens_mul : typeIDensity d = typeIDensity d₁ * typeIDensity d₂ := by
    rw [← hd_eq]
    exact typeIDensity_mul_of_coprime (by omega) (by omega) hcop
  have hA := abs_coprimeCubicDivSet_card_sub_le hN hd
  have hB := abs_smoothCompTypeISum_general_le (X := X) hQ hd
  have hX_ne : (X : ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
  have hE_pos : 0 < ∏ p ∈ Q.primeFactors, compEulerFactor p :=
    Finset.prod_pos (fun p _ => compEulerFactor_pos p)
  have hE_ne : (∏ p ∈ Q.primeFactors, compEulerFactor p) ≠ 0 := hE_pos.ne'
  have hmain_B : compScale N X Q *
      (((X : ℝ) / (d₂ : ℝ)) * (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d₁) =
      coprimeLatticeDensity 1 * typeIDensity d₁ * (1 / (d₂ : ℝ)) * (N : ℝ) ^ 2 := by
    unfold compScale
    field_simp [hX_ne, hE_ne]
  have hmain_diff : coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2 -
      coprimeLatticeDensity 1 * typeIDensity d₁ * (1 / (d₂ : ℝ)) * (N : ℝ) ^ 2 =
      typeIMainDiscrepancy Q d * (N : ℝ) ^ 2 := by
    unfold typeIMainDiscrepancy
    rw [hdens_mul]
    ring
  have hsplit : ((coprimeCubicDivSet N d).card : ℝ) - compScale N X Q * smoothCompTypeISum X Q d -
      typeIMainDiscrepancy Q d * (N : ℝ) ^ 2 =
      (((coprimeCubicDivSet N d).card : ℝ) - coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2) -
      compScale N X Q * (smoothCompTypeISum X Q d -
        ((X : ℝ) / (d₂ : ℝ)) * (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d₁) := by
    rw [mul_sub, hmain_B, ← hmain_diff]
    ring
  rw [hsplit]
  have htri := abs_sub
    (((coprimeCubicDivSet N d).card : ℝ) - coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2)
    (compScale N X Q * (smoothCompTypeISum X Q d -
      ((X : ℝ) / (d₂ : ℝ)) * (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d₁))
  rw [abs_mul, abs_of_nonneg (compScale_nonneg N X Q)] at htri
  have hB' := mul_le_mul_of_nonneg_left hB (compScale_nonneg N X Q)
  have hdens_le : (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d₁ ≤
      ∏ p ∈ Q.primeFactors, compEulerFactor p := by
    simpa using mul_le_mul_of_nonneg_left
      (typeIDensity_le_one (hQ.squarefree_of_dvd (Nat.gcd_dvd_right d Q))) hE_pos.le
  have hB'' : compScale N X Q *
      ((5 : ℝ) ^ Q.primeFactors.card +
        (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d₁) ≤
      compScale N X Q *
        ((5 : ℝ) ^ Q.primeFactors.card + ∏ p ∈ Q.primeFactors, compEulerFactor p) :=
    mul_le_mul_of_nonneg_left (by linarith) (compScale_nonneg N X Q)
  linarith

/-- Summed general-modulus Type I difference error over ALL squarefree d in [1, D]. -/
theorem sum_abs_typeI_diff_general_le {N X Q D : ℕ} (hN : 1 ≤ N) (hX : 1 ≤ X) (hD : 1 ≤ D)
    (hQ : Squarefree Q) :
    (∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
      |((coprimeCubicDivSet N d).card : ℝ) - compScale N X Q * smoothCompTypeISum X Q d -
        typeIMainDiscrepancy Q d * (N : ℝ) ^ 2|) ≤
      3 * (N : ℝ) * (D : ℝ) * (Real.log (N : ℝ) + 2) * (Real.log (D : ℝ) + 1) ^ 2 +
        (D : ℝ) * (compScale N X Q *
          ((5 : ℝ) ^ Q.primeFactors.card + ∏ p ∈ Q.primeFactors, compEulerFactor p)) := by
  have hE_pos : 0 < ∏ p ∈ Q.primeFactors, compEulerFactor p :=
    Finset.prod_pos (fun p _ => compEulerFactor_pos p)
  have hper : ∀ d ∈ (Finset.Icc 1 D).filter Squarefree,
      |((coprimeCubicDivSet N d).card : ℝ) - compScale N X Q * smoothCompTypeISum X Q d -
          typeIMainDiscrepancy Q d * (N : ℝ) ^ 2| ≤
        |((coprimeCubicDivSet N d).card : ℝ) - coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2| +
        compScale N X Q *
          ((5 : ℝ) ^ Q.primeFactors.card + ∏ p ∈ Q.primeFactors, compEulerFactor p) := by
    intro d hd_mem
    have hd : Squarefree d := (Finset.mem_filter.mp hd_mem).2
    set d₁ : ℕ := Nat.gcd d Q
    set d₂ : ℕ := d / d₁
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd.ne_zero
    have hd₁_pos : 1 ≤ d₁ := Nat.gcd_pos_of_pos_left Q hd_pos
    have hd₂_pos : 1 ≤ d₂ := Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left d Q)) hd₁_pos
    have hd_eq : d₁ * d₂ = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d Q)
    have hcop : Nat.Coprime d₁ d₂ :=
      (coprime_div_gcd_of_squarefree (Q := Q) hd).coprime_dvd_left (Nat.gcd_dvd_right d Q)
    have hdens_mul : typeIDensity d = typeIDensity d₁ * typeIDensity d₂ := by
      rw [← hd_eq]
      exact typeIDensity_mul_of_coprime (by omega) (by omega) hcop
    have hB := abs_smoothCompTypeISum_general_le (X := X) hQ hd
    have hX_ne : (X : ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
    have hE_ne : (∏ p ∈ Q.primeFactors, compEulerFactor p) ≠ 0 := hE_pos.ne'
    have hmain_B : compScale N X Q *
        (((X : ℝ) / (d₂ : ℝ)) * (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d₁) =
        coprimeLatticeDensity 1 * typeIDensity d₁ * (1 / (d₂ : ℝ)) * (N : ℝ) ^ 2 := by
      unfold compScale
      field_simp [hX_ne, hE_ne]
    have hmain_diff : coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2 -
        coprimeLatticeDensity 1 * typeIDensity d₁ * (1 / (d₂ : ℝ)) * (N : ℝ) ^ 2 =
        typeIMainDiscrepancy Q d * (N : ℝ) ^ 2 := by
      unfold typeIMainDiscrepancy
      rw [hdens_mul]
      ring
    have hsplit : ((coprimeCubicDivSet N d).card : ℝ) - compScale N X Q * smoothCompTypeISum X Q d -
        typeIMainDiscrepancy Q d * (N : ℝ) ^ 2 =
        (((coprimeCubicDivSet N d).card : ℝ) - coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2) -
        compScale N X Q * (smoothCompTypeISum X Q d -
          ((X : ℝ) / (d₂ : ℝ)) * (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d₁) := by
      rw [mul_sub, hmain_B, ← hmain_diff]
      ring
    rw [hsplit]
    have htri := abs_sub
      (((coprimeCubicDivSet N d).card : ℝ) - coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2)
      (compScale N X Q * (smoothCompTypeISum X Q d -
        ((X : ℝ) / (d₂ : ℝ)) * (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d₁))
    rw [abs_mul, abs_of_nonneg (compScale_nonneg N X Q)] at htri
    have hB' := mul_le_mul_of_nonneg_left hB (compScale_nonneg N X Q)
    have hdens_le : (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d₁ ≤
        ∏ p ∈ Q.primeFactors, compEulerFactor p := by
      simpa using mul_le_mul_of_nonneg_left
        (typeIDensity_le_one (hQ.squarefree_of_dvd (Nat.gcd_dvd_right d Q))) hE_pos.le
    have hB'' : compScale N X Q *
        ((5 : ℝ) ^ Q.primeFactors.card +
          (∏ p ∈ Q.primeFactors, compEulerFactor p) * typeIDensity d₁) ≤
        compScale N X Q *
          ((5 : ℝ) ^ Q.primeFactors.card + ∏ p ∈ Q.primeFactors, compEulerFactor p) :=
      mul_le_mul_of_nonneg_left (by linarith) (compScale_nonneg N X Q)
    linarith
  have h1 := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib] at h1
  have hA_sum := sum_abs_typeI_error_le N D hN hD
  have hB_sum : ∑ _d ∈ (Finset.Icc 1 D).filter Squarefree,
        compScale N X Q *
          ((5 : ℝ) ^ Q.primeFactors.card + ∏ p ∈ Q.primeFactors, compEulerFactor p) ≤
      (D : ℝ) * (compScale N X Q *
        ((5 : ℝ) ^ Q.primeFactors.card + ∏ p ∈ Q.primeFactors, compEulerFactor p)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.Icc 1 D).filter Squarefree).card : ℝ) ≤ (D : ℝ) := by
      have hle : ((Finset.Icc 1 D).filter Squarefree).card ≤ (Finset.Icc 1 D).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at hle
      exact_mod_cast hle
    exact mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (compScale_nonneg N X Q) (by positivity))
  linarith

/-! ## Section 3: Power-Saving o(N^2) Asymptotic for Fixed-Y Type I Error -/

/-- For any fixed Y and any modulus cutoff D(N) satisfying 1 <= D(N) <= N^(1 - alpha)
    (with 0 < alpha <= 1), the summed general-modulus Type I discrepancy error divided by N^2
    tends to 0 as N -> infinity. -/
theorem tendsto_typeI_diff_general_div_sq_zero (Y : ℕ) {D : ℕ → ℕ} {α : ℝ}
    (hα : 0 < α) (_hα1 : α ≤ 1)
    (hD_pos : ∀ N : ℕ, 3 ≤ N → 1 ≤ D N)
    (hD_le : ∀ N : ℕ, 3 ≤ N → (D N : ℝ) ≤ (N : ℝ) ^ (1 - α)) :
    Tendsto
      (fun N : ℕ =>
        (∑ d ∈ (Finset.Icc 1 (D N)).filter Squarefree,
          |((coprimeCubicDivSet N d).card : ℝ) -
            compScale N (3 * N ^ 3) (primorial Y) * smoothCompTypeISum (3 * N ^ 3) (primorial Y) d -
            typeIMainDiscrepancy (primorial Y) d * (N : ℝ) ^ 2|) / (N : ℝ) ^ 2)
      atTop (nhds 0) := by
  set Q : ℕ := primorial Y
  have hQ : Squarefree Q := squarefree_primorial Y
  set K_Q : ℝ := (5 : ℝ) ^ Q.primeFactors.card + ∏ p ∈ Q.primeFactors, compEulerFactor p
  have hE_pos : 0 < ∏ p ∈ Q.primeFactors, compEulerFactor p :=
    Finset.prod_pos (fun p _ => compEulerFactor_pos p)
  have hK_nn : 0 ≤ K_Q := by positivity
  set C_Q : ℝ := mainTermConst Y * K_Q
  have hM_nn : 0 ≤ mainTermConst Y := by
    unfold mainTermConst
    have h1 : 0 ≤ coprimeLatticeDensity 1 := coprimeLatticeDensity_one_pos.le
    have h2 : 0 < ∏ p ∈ primeSet Y, (1 - 1 / (p : ℝ) ^ 2) := prod_one_sub_inv_sq_pos Y
    have h3 : 0 ≤ ∏ p ∈ primeSet Y, localFactor p :=
      Finset.prod_nonneg (fun p hp => by
        rw [localFactor_eq_Lchi3InvEulerFactor_mul_eulerCorrection (Finset.mem_filter.mp hp).2]
        have hcomp : localFactor p = (1 - 1 / (p : ℝ) ^ 2) * (compEulerFactor p)⁻¹ :=
          (localFactor_eq_coprime_mul_inv_compEulerFactor (Finset.mem_filter.mp hp).2).symm
        rw [← localFactor_eq_Lchi3InvEulerFactor_mul_eulerCorrection (Finset.mem_filter.mp hp).2, hcomp]
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        have h1p : 0 ≤ 1 - 1 / (p : ℝ) ^ 2 := by
          have : 1 / (p : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
          linarith
        exact mul_nonneg h1p (inv_nonneg.mpr (compEulerFactor_pos p).le))
    positivity
  have hC_nn : 0 ≤ C_Q := mul_nonneg hM_nn hK_nn
  refine tendsto_div_sq_of_power_saving (C := 100 + C_Q) (α := α) (k := 3) hα ?_
  intro N hN
  have hN1 : 1 ≤ N := by omega
  have hX1 : 1 ≤ 3 * N ^ 3 := by
    have : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N (by omega)
    omega
  have hD1 : 1 ≤ D N := hD_pos N hN
  have hNR_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have he : Real.exp 1 ≤ (3 : ℝ) := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have := Real.log_le_log (Real.exp_pos 1) (le_trans he hNR_ge3)
    rwa [Real.log_exp] at this
  have hsum_nn : 0 ≤ ∑ d ∈ (Finset.Icc 1 (D N)).filter Squarefree,
      |((coprimeCubicDivSet N d).card : ℝ) -
        compScale N (3 * N ^ 3) Q * smoothCompTypeISum (3 * N ^ 3) Q d -
        typeIMainDiscrepancy Q d * (N : ℝ) ^ 2| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  rw [abs_of_nonneg hsum_nn]
  have hbound := sum_abs_typeI_diff_general_le (X := 3 * N ^ 3) hN1 hX1 hD1 hQ
  have hDN_le : (D N : ℝ) ≤ (N : ℝ) ^ (1 - α) := hD_le N hN
  have hDN_le_N : (D N : ℝ) ≤ (N : ℝ) := by
    calc (D N : ℝ) ≤ (N : ℝ) ^ (1 - α) := hDN_le
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (N : ℝ) := Real.rpow_one _
  have hlogD_le : Real.log (D N : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast hD1) hDN_le_N
  -- Term 1: 3 * N * D * (log N + 2) * (log D + 1)^2 <= 36 * N^(2 - alpha) * (log N)^3
  have hT1 : 3 * (N : ℝ) * (D N : ℝ) * (Real.log (N : ℝ) + 2) * (Real.log (D N : ℝ) + 1) ^ 2 ≤
      36 * (N : ℝ) ^ (2 - α) * (Real.log (N : ℝ)) ^ 3 := by
    have h1 : Real.log (N : ℝ) + 2 ≤ 3 * Real.log (N : ℝ) := by linarith
    have h2 : Real.log (D N : ℝ) + 1 ≤ 2 * Real.log (N : ℝ) := by linarith
    have h2nn : 0 ≤ Real.log (D N : ℝ) + 1 := by
      have : 0 ≤ Real.log (D N : ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
      linarith
    have h2sq : (Real.log (D N : ℝ) + 1) ^ 2 ≤ (2 * Real.log (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ h2nn h2 2
    have hpow : (N : ℝ) * (N : ℝ) ^ (1 - α) = (N : ℝ) ^ (2 - α) := by
      calc (N : ℝ) * (N : ℝ) ^ (1 - α)
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 - α) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (1 + (1 - α)) := (Real.rpow_add hNR_pos 1 (1 - α)).symm
        _ = (N : ℝ) ^ (2 - α) := by ring_nf
    have hND : (N : ℝ) * (D N : ℝ) ≤ (N : ℝ) ^ (2 - α) := by
      rw [← hpow]
      exact mul_le_mul_of_nonneg_left hDN_le hNR_pos.le
    have hprod_log : (Real.log (N : ℝ) + 2) * (Real.log (D N : ℝ) + 1) ^ 2 ≤
        (3 * Real.log (N : ℝ)) * (2 * Real.log (N : ℝ)) ^ 2 :=
      mul_le_mul h1 h2sq (sq_nonneg _) (by positivity)
    have hmul := mul_le_mul hND hprod_log (by positivity) (by positivity)
    nlinarith
  -- Term 2: D * compScale N (3*N^3) Q * K_Q <= C_Q * N^(2 - alpha) * (log N)^3
  have hT2 : (D N : ℝ) * (compScale N (3 * N ^ 3) Q * K_Q) ≤
      C_Q * (N : ℝ) ^ (2 - α) * (Real.log (N : ℝ)) ^ 3 := by
    have hscale := compScale_mul_X_eq N (3 * N ^ 3) Y hX1
    have hX_pos : (0 : ℝ) < ((3 * N ^ 3 : ℕ) : ℝ) := by exact_mod_cast hX1
    have hcs : compScale N (3 * N ^ 3) Q = mainTermConst Y * (N : ℝ) ^ 2 / ((3 * N ^ 3 : ℕ) : ℝ) := by
      rw [eq_div_iff hX_pos.ne']
      exact hscale
    have hcs_le : compScale N (3 * N ^ 3) Q ≤ mainTermConst Y * (N : ℝ) := by
      rw [hcs, div_le_iff₀ hX_pos]
      have hcast : ((3 * N ^ 3 : ℕ) : ℝ) = 3 * (N : ℝ) ^ 3 := by push_cast; ring
      rw [hcast]
      have hNsq : (N : ℝ) ^ 2 ≤ (N : ℝ) * (3 * (N : ℝ) ^ 3) := by nlinarith
      nlinarith
    have hpow : (N : ℝ) * (N : ℝ) ^ (1 - α) = (N : ℝ) ^ (2 - α) := by
      calc (N : ℝ) * (N : ℝ) ^ (1 - α)
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 - α) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (1 + (1 - α)) := (Real.rpow_add hNR_pos 1 (1 - α)).symm
        _ = (N : ℝ) ^ (2 - α) := by ring_nf
    have hlog3 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlogN_ge1 3
      simpa using this
    calc (D N : ℝ) * (compScale N (3 * N ^ 3) Q * K_Q)
        ≤ (N : ℝ) ^ (1 - α) * ((mainTermConst Y * (N : ℝ)) * K_Q) := by
          refine mul_le_mul hDN_le (mul_le_mul_of_nonneg_right hcs_le hK_nn)
            (mul_nonneg (compScale_nonneg _ _ _) hK_nn) (by positivity)
      _ = C_Q * ((N : ℝ) * (N : ℝ) ^ (1 - α)) := by dsimp [C_Q]; ring
      _ = C_Q * (N : ℝ) ^ (2 - α) := by rw [hpow]
      _ ≤ C_Q * (N : ℝ) ^ (2 - α) * (Real.log (N : ℝ)) ^ 3 := by
          have : 0 ≤ C_Q * (N : ℝ) ^ (2 - α) := by positivity
          nlinarith
  have h100 : (36 : ℝ) * (N : ℝ) ^ (2 - α) * (Real.log (N : ℝ)) ^ 3 ≤
      100 * (N : ℝ) ^ (2 - α) * (Real.log (N : ℝ)) ^ 3 := by
    have : 0 ≤ (N : ℝ) ^ (2 - α) * (Real.log (N : ℝ)) ^ 3 := by positivity
    linarith
  have hlog_mono : (Real.log (N : ℝ)) ^ 3 ≤ (Real.log (N : ℝ) + 2) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  have hfinal_mono : (100 + C_Q) * (N : ℝ) ^ (2 - α) * (Real.log (N : ℝ)) ^ 3 ≤
      (100 + C_Q) * (N : ℝ) ^ (2 - α) * (Real.log (N : ℝ) + 2) ^ 3 :=
    mul_le_mul_of_nonneg_left hlog_mono (by positivity)
  linarith [show (100 + C_Q) * (N : ℝ) ^ (2 - α) * (Real.log (N : ℝ)) ^ 3 =
    100 * (N : ℝ) ^ (2 - α) * (Real.log (N : ℝ)) ^ 3 +
    C_Q * (N : ℝ) ^ (2 - α) * (Real.log (N : ℝ)) ^ 3 by ring]

end HeathBrown2001
