import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.BasicSetup
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.CongruenceDensity

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

/-- Maximum index k >= 1 such that (2 * k)^2 + b^4 <= X (for b^4 <= X). -/
def maxEvenIdx (X b : ℕ) : ℕ :=
  Nat.sqrt (X - b ^ 4) / 2

/-- Odd primes p with p^4 <= X. -/
noncomputable def oddPrimesIn (X : ℕ) : Finset ℕ := by
  letI := Classical.propDecidable
  exact (Finset.Icc 3 X).filter (fun p => Nat.Prime p ∧ p ≠ 2 ∧ p ^ 4 ≤ X)

/-- Number of k in [1, M] with p not dividing k and d dividing (2 * k)^2 + p^4. -/
def countCoprimeEvenCong (p d M : ℕ) : ℕ :=
  ((Finset.Icc 1 M).filter (fun k => ¬ p ∣ k ∧ d ∣ (2 * k) ^ 2 + p ^ 4)).card

/-- Main term mass for the sequence a^2 + p^4 <= X. -/
noncomputable def mainTermA (X : ℕ) : ℝ :=
  ∑ p ∈ oddPrimesIn X, ((maxEvenIdx X p - maxEvenIdx X p / p : ℕ) : ℝ)

/-- Odd squarefree moduli up to D. -/
noncomputable def oddSqfModuli (D : ℕ) : Finset ℕ := by
  letI := Classical.propDecidable
  exact (Finset.Icc 1 D).filter (fun d => Odd d ∧ Squarefree d)

/-- Characterization of even a >= 1 with a^2 + b^4 <= X via maxEvenIdx. -/
lemma two_mul_sq_add_pow_four_le_iff {X b k : ℕ} (hb : b ^ 4 ≤ X) :
    (2 * k) ^ 2 + b ^ 4 ≤ X ↔ k ≤ maxEvenIdx X b := by
  unfold maxEvenIdx
  constructor
  · intro h
    have hsq : (2 * k) ^ 2 ≤ X - b ^ 4 := by omega
    have hle : 2 * k ≤ Nat.sqrt (X - b ^ 4) := Nat.le_sqrt.mpr (by nlinarith)
    omega
  · intro h
    have hle : 2 * k ≤ Nat.sqrt (X - b ^ 4) := by omega
    have hsq : (2 * k) ^ 2 ≤ X - b ^ 4 := by
      have h1 := Nat.le_sqrt.mp hle
      nlinarith
    omega

/-- Bound on maxEvenIdx X b by Nat.sqrt X / 2. -/
lemma maxEvenIdx_le_sqrt_div_two (X b : ℕ) : maxEvenIdx X b ≤ Nat.sqrt X / 2 := by
  unfold maxEvenIdx
  exact Nat.div_le_div_right (Nat.sqrt_le_sqrt (Nat.sub_le X (b ^ 4)))

/-- Fiber decomposition of the divisibility count over odd primes p. -/
theorem sum_repCount_dvd_eq_sum_primes (X d : ℕ) :
    (∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), repCount X n) =
      ∑ p ∈ oddPrimesIn X, countCoprimeEvenCong p d (maxEvenIdx X p) := by
  rw [sum_repCount_dvd]
  have hcard : ((oddPrimePairs X).filter (fun ap => d ∣ ap.1 ^ 2 + ap.2 ^ 4)).card =
      ((oddPrimesIn X).sigma (fun p =>
        (Finset.Icc 1 (maxEvenIdx X p)).filter (fun k =>
          ¬ p ∣ k ∧ d ∣ (2 * k) ^ 2 + p ^ 4))).card := by
    apply Finset.card_bij (fun (ap : ℕ × ℕ) _ => (⟨ap.2, ap.1 / 2⟩ : Σ _ : ℕ, ℕ))
    · intro ap hap
      simp only [Finset.mem_filter, oddPrimePairs, Finset.mem_product, Finset.mem_Icc] at hap
      rcases hap with ⟨⟨⟨⟨ha1, _⟩, ⟨hp3, hpX⟩⟩, ha_even, hp_prime, hp_ne2, hcop, hle⟩, hdvd⟩
      have hp4_le : ap.2 ^ 4 ≤ X := by omega
      rcases ha_even with ⟨k, hk⟩
      have hk_eq : ap.1 / 2 = k := by omega
      have ha_eq : 2 * k = ap.1 := by omega
      have hk1 : 1 ≤ k := by omega
      have hk_le : k ≤ maxEvenIdx X ap.2 :=
        (two_mul_sq_add_pow_four_le_iff hp4_le).mp (by rwa [ha_eq])
      have hndvd : ¬ ap.2 ∣ k := by
        intro hpk
        have hpa : ap.2 ∣ ap.1 := by
          rw [← ha_eq]
          exact dvd_mul_of_dvd_right hpk 2
        have hp1 : ap.2 ∣ Nat.gcd ap.1 ap.2 := Nat.dvd_gcd hpa (dvd_refl ap.2)
        rw [hcop] at hp1
        exact hp_prime.not_dvd_one hp1
      simp only [Finset.mem_sigma, oddPrimesIn, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨hp3, hpX⟩, hp_prime, hp_ne2, hp4_le⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [hk_eq]; exact hk1
      · rw [hk_eq]; exact hk_le
      · rw [hk_eq]; exact hndvd
      · rw [hk_eq, ha_eq]; exact hdvd
    · intro ap₁ hap₁ ap₂ hap₂ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hp_eq, hk_eq⟩
      simp only [Finset.mem_filter, oddPrimePairs] at hap₁ hap₂
      rcases hap₁.1.2.1 with ⟨k₁, hk₁⟩
      rcases hap₂.1.2.1 with ⟨k₂, hk₂⟩
      have ha_eq : ap₁.1 = ap₂.1 := by omega
      exact Prod.ext ha_eq hp_eq
    · intro s hs
      rcases s with ⟨p, k⟩
      simp only [Finset.mem_sigma, oddPrimesIn, Finset.mem_filter, Finset.mem_Icc] at hs
      rcases hs with ⟨⟨⟨hp3, hpX⟩, hp_prime, hp_ne2, hp4_le⟩, ⟨hk1, hk_le⟩, hndvd, hdvd⟩
      have hle : (2 * k) ^ 2 + p ^ 4 ≤ X := (two_mul_sq_add_pow_four_le_iff hp4_le).mpr hk_le
      have h2k_sq : 2 * k ≤ (2 * k) ^ 2 := by nlinarith
      have h2k_le : 2 * k ≤ X := by omega
      have hcop : Nat.Coprime (2 * k) p := by
        rw [Nat.coprime_comm]
        apply hp_prime.coprime_iff_not_dvd.mpr
        intro hdiv
        rcases hp_prime.dvd_mul.mp hdiv with h2 | hk
        · have hle2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
          omega
        · exact hndvd hk
      refine ⟨(2 * k, p), ?_, ?_⟩
      · simp only [Finset.mem_filter, oddPrimePairs, Finset.mem_product, Finset.mem_Icc]
        refine ⟨⟨⟨⟨by omega, h2k_le⟩, ⟨hp3, hpX⟩⟩, ⟨k, by ring⟩, hp_prime, hp_ne2, hcop, hle⟩,
          hdvd⟩
      · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
        omega
  rw [hcard, Finset.card_sigma]
  rfl

/-- When an odd prime p divides d, countCoprimeEvenCong p d M is zero. -/
lemma countCoprimeEvenCong_eq_zero_of_dvd {p d M : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hpd : p ∣ d) : countCoprimeEvenCong p d M = 0 := by
  unfold countCoprimeEvenCong
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ hk
  rcases hk with ⟨hndvd, hdvd⟩
  have hp_sum : p ∣ (2 * k) ^ 2 + p ^ 4 := dvd_trans hpd hdvd
  have hp_p4 : p ∣ p ^ 4 := dvd_pow_self p (by norm_num)
  have hp_sq : p ∣ (2 * k) ^ 2 := (Nat.dvd_add_left hp_p4).mp hp_sum
  have hp_2k : p ∣ 2 * k := hp.dvd_of_dvd_pow hp_sq
  rcases hp.dvd_mul.mp hp_2k with hp_two | hp_k
  · have hle2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp_two
    have hge2 : 2 ≤ p := hp.two_le
    omega
  · exact hndvd hp_k

/-- Exact inclusion-exclusion for countCoprimeEvenCong when p does not divide d. -/
theorem countCoprimeEvenCong_eq_sub {p d M : ℕ} (hp : Nat.Prime p) (hndvd : ¬ p ∣ d) :
    countCoprimeEvenCong p d M + countEvenCong p d (M / p) = countEvenCong (p ^ 2) d M := by
  unfold countCoprimeEvenCong countEvenCong
  have hcop : Nat.Coprime d (p ^ 2) := (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right 2
  have hdiv_card : ((Finset.Icc 1 (M / p)).filter (fun k' => d ∣ (2 * k') ^ 2 + p ^ 2)).card =
      ((Finset.Icc 1 M).filter (fun k => p ∣ k ∧ d ∣ (2 * k) ^ 2 + (p ^ 2) ^ 2)).card := by
    apply Finset.card_bij (fun (k' : ℕ) _ => p * k')
    · intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk' ⊢
      rcases hk' with ⟨⟨hk1, hk_le⟩, hdvd⟩
      have hp_pos : 1 ≤ p := hp.one_le
      have hpk_le : p * k' ≤ M := by
        calc p * k' ≤ p * (M / p) := Nat.mul_le_mul_left p hk_le
          _ ≤ M := Nat.mul_div_le M p
      have hpk1 : 1 ≤ p * k' := by nlinarith
      have hdvd' : d ∣ (2 * (p * k')) ^ 2 + (p ^ 2) ^ 2 := by
        have hfac : (2 * (p * k')) ^ 2 + (p ^ 2) ^ 2 = p ^ 2 * ((2 * k') ^ 2 + p ^ 2) := by ring
        rw [hfac]
        exact dvd_mul_of_dvd_right hdvd (p ^ 2)
      exact ⟨⟨hpk1, hpk_le⟩, dvd_mul_right p k', hdvd'⟩
    · intro k₁ _ k₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hp.pos heq
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      rcases hk with ⟨⟨hk1, hkM⟩, ⟨k', rfl⟩, hdvd⟩
      have hk'1 : 1 ≤ k' := by
        by_contra h0
        have hk0 : k' = 0 := by omega
        subst hk0
        simp at hk1
      have hk'_le : k' ≤ M / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; exact hkM)
      have hfac : (2 * (p * k')) ^ 2 + (p ^ 2) ^ 2 = p ^ 2 * ((2 * k') ^ 2 + p ^ 2) := by ring
      rw [hfac] at hdvd
      have hdvd' : d ∣ (2 * k') ^ 2 + p ^ 2 := hcop.dvd_of_dvd_mul_left hdvd
      refine ⟨k', ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hk'1, hk'_le⟩, hdvd'⟩
  rw [hdiv_card]
  have hpow : ∀ k : ℕ, (2 * k) ^ 2 + p ^ 4 = (2 * k) ^ 2 + (p ^ 2) ^ 2 := fun k => by ring
  have hrew : ((Finset.Icc 1 M).filter (fun k => ¬ p ∣ k ∧ d ∣ (2 * k) ^ 2 + p ^ 4)) =
      ((Finset.Icc 1 M).filter (fun k => ¬ p ∣ k ∧ d ∣ (2 * k) ^ 2 + (p ^ 2) ^ 2)) := by
    congr 1
    ext k
    rw [hpow]
  rw [hrew, ← Finset.card_union_of_disjoint]
  · congr 1
    ext k
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter] at hk1 hk2
    exact hk1.2.1 hk2.2.1

/-- Single-prime, single-modulus Type I error bound: error is at most 2 * rho d. -/
theorem abs_countCoprimeEvenCong_sub_main_le {p d M : ℕ} (hp : Nat.Prime p)
    (hd : 0 < d) (hodd : Odd d) (hndvd : ¬ p ∣ d) :
    |(countCoprimeEvenCong p d M : ℝ) - ((M - M / p : ℕ) : ℝ) * (rho d : ℝ) / (d : ℝ)| ≤
      2 * (rho d : ℝ) := by
  have hcop1 : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hndvd
  have hcop2 : Nat.Coprime (p ^ 2) d := hcop1.pow_left 2
  have h1 := abs_countEvenCong_sub_main_le (c := p ^ 2) (M := M) hd hodd hcop2
  have h2 := abs_countEvenCong_sub_main_le (c := p) (M := M / p) hd hodd hcop1
  have hsum_nat := countCoprimeEvenCong_eq_sub (M := M) hp hndvd
  have hsum_real : (countCoprimeEvenCong p d M : ℝ) =
      (countEvenCong (p ^ 2) d M : ℝ) - (countEvenCong p d (M / p) : ℝ) := by
    have hcast : (countCoprimeEvenCong p d M : ℝ) + (countEvenCong p d (M / p) : ℝ) =
        (countEvenCong (p ^ 2) d M : ℝ) := by exact_mod_cast hsum_nat
    linarith
  have hsub_M : ((M - M / p : ℕ) : ℝ) = (M : ℝ) - ((M / p : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.div_le_self M p)]
  rw [hsum_real, hsub_M]
  have hdecomp : ((countEvenCong (p ^ 2) d M : ℝ) - (countEvenCong p d (M / p) : ℝ)) -
      ((M : ℝ) - ((M / p : ℕ) : ℝ)) * (rho d : ℝ) / (d : ℝ) =
      ((countEvenCong (p ^ 2) d M : ℝ) - (M : ℝ) * (rho d : ℝ) / (d : ℝ)) -
      ((countEvenCong p d (M / p) : ℝ) - ((M / p : ℕ) : ℝ) * (rho d : ℝ) / (d : ℝ)) := by
    ring
  rw [hdecomp]
  calc |((countEvenCong (p ^ 2) d M : ℝ) - (M : ℝ) * (rho d : ℝ) / (d : ℝ)) -
        ((countEvenCong p d (M / p) : ℝ) - ((M / p : ℕ) : ℝ) * (rho d : ℝ) / (d : ℝ))|
      ≤ |(countEvenCong (p ^ 2) d M : ℝ) - (M : ℝ) * (rho d : ℝ) / (d : ℝ)| +
        |(countEvenCong p d (M / p) : ℝ) - ((M / p : ℕ) : ℝ) * (rho d : ℝ) / (d : ℝ)| :=
          abs_sub _ _
    _ ≤ (rho d : ℝ) + (rho d : ℝ) := by linarith
    _ = 2 * (rho d : ℝ) := by ring

/-- Single-modulus Type I error bound for the full sequence a^2 + p^4 <= X. -/
theorem abs_sum_repCount_dvd_sub_main_le (X : ℕ) {d : ℕ} (hd : 0 < d) (hodd : Odd d) :
    |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), repCount X n : ℕ) : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * mainTermA X| ≤
      2 * (rho d : ℝ) * ((oddPrimesIn X).card : ℝ) +
        ((rho d : ℝ) / (d : ℝ)) *
          ∑ p ∈ (oddPrimesIn X).filter (fun p => p ∣ d), (maxEvenIdx X p : ℝ) := by
  rw [sum_repCount_dvd_eq_sum_primes, Nat.cast_sum]
  unfold mainTermA
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ p ∈ oddPrimesIn X,
        ((countCoprimeEvenCong p d (maxEvenIdx X p) : ℝ) -
          (rho d : ℝ) / (d : ℝ) * ((maxEvenIdx X p - maxEvenIdx X p / p : ℕ) : ℝ))|
      ≤ ∑ p ∈ oddPrimesIn X,
        |(countCoprimeEvenCong p d (maxEvenIdx X p) : ℝ) -
          (rho d : ℝ) / (d : ℝ) * ((maxEvenIdx X p - maxEvenIdx X p / p : ℕ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ oddPrimesIn X,
        (2 * (rho d : ℝ) + if p ∣ d then (rho d : ℝ) / (d : ℝ) * (maxEvenIdx X p : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro p hp
          simp only [oddPrimesIn, Finset.mem_filter] at hp
          rcases hp with ⟨_, hp_prime, hp_ne2, _⟩
          by_cases hpd : p ∣ d
          · simp only [hpd, ↓reduceIte]
            rw [countCoprimeEvenCong_eq_zero_of_dvd hp_prime hp_ne2 hpd]
            simp only [Nat.cast_zero, zero_sub, abs_neg]
            have hnonneg : 0 ≤ (rho d : ℝ) / (d : ℝ) *
                ((maxEvenIdx X p - maxEvenIdx X p / p : ℕ) : ℝ) := by positivity
            rw [abs_of_nonneg hnonneg]
            have hle_M : ((maxEvenIdx X p - maxEvenIdx X p / p : ℕ) : ℝ) ≤ (maxEvenIdx X p : ℝ) := by
              exact_mod_cast Nat.sub_le (maxEvenIdx X p) (maxEvenIdx X p / p)
            have hfac : (rho d : ℝ) / (d : ℝ) * ((maxEvenIdx X p - maxEvenIdx X p / p : ℕ) : ℝ) ≤
                (rho d : ℝ) / (d : ℝ) * (maxEvenIdx X p : ℝ) :=
              mul_le_mul_of_nonneg_left hle_M (by positivity)
            have hrho0 : (0 : ℝ) ≤ 2 * (rho d : ℝ) := by positivity
            linarith
          · simp only [hpd, ↓reduceIte, add_zero]
            have h := abs_countCoprimeEvenCong_sub_main_le (M := maxEvenIdx X p)
              hp_prime hd hodd hpd
            have hcomm : (rho d : ℝ) / (d : ℝ) * ((maxEvenIdx X p - maxEvenIdx X p / p : ℕ) : ℝ) =
                ((maxEvenIdx X p - maxEvenIdx X p / p : ℕ) : ℝ) * (rho d : ℝ) / (d : ℝ) := by
              ring
            rw [hcomm]
            exact h
    _ = 2 * (rho d : ℝ) * ((oddPrimesIn X).card : ℝ) +
        ((rho d : ℝ) / (d : ℝ)) *
          ∑ p ∈ (oddPrimesIn X).filter (fun p => p ∣ d), (maxEvenIdx X p : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite,
            Finset.sum_const_zero, add_zero, Finset.mul_sum]
          ring

/-- Elementary harmonic sum upper bound: sum_{k=1}^D 1/k <= log D + 1 for D >= 1. -/
theorem harmonic_sum_le_log_add_one {D : ℕ} (hD : 1 ≤ D) :
    (∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k : ℝ)) ≤ Real.log (D : ℝ) + 1 := by
  induction D with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn
      simp
    · have hn1 : 1 ≤ n := by omega
      have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnotmem]
      have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos n)
        have hratio_pos : (0 : ℝ) < (n : ℝ) / ((n + 1 : ℕ) : ℝ) := div_pos hn_pos hn1_pos
        have hlog := Real.log_le_sub_one_of_pos hratio_pos
        rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at hlog
        have hsub : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp
          ring
        rw [hsub] at hlog
        linarith
      linarith [ih hn1]

/-- Divisor sum upper bound: sum_{d=1}^D tau(d) <= D * (log D + 1). -/
theorem sum_divisors_card_le {D : ℕ} (hD : 1 ≤ D) :
    (∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ)) ≤ (D : ℝ) * (Real.log (D : ℝ) + 1) := by
  have hnat : (∑ d ∈ Finset.Icc 1 D, d.divisors.card) =
      ∑ k ∈ Finset.Icc 1 D, (D / k) := by
    have h1 : (∑ d ∈ Finset.Icc 1 D, d.divisors.card) =
        ((Finset.Icc 1 D).sigma (fun d => d.divisors)).card := by
      rw [Finset.card_sigma]
    have h2 : (∑ k ∈ Finset.Icc 1 D, D / k) =
        ((Finset.Icc 1 D).sigma (fun k => Finset.Icc 1 (D / k))).card := by
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro k _
      simp
    rw [h1, h2]
    apply Finset.card_bij (fun (p : Σ _ : ℕ, ℕ) _ => (⟨p.2, p.1 / p.2⟩ : Σ _ : ℕ, ℕ))
    · intro p hp
      rcases p with ⟨d, k⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨hd1, hdD⟩, hkd, hd0⟩
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkd (by omega)
      have hkD : k ≤ D := le_trans (Nat.le_of_dvd (by omega) hkd) hdD
      have hq1 : 1 ≤ d / k := Nat.div_pos (Nat.le_of_dvd (by omega) hkd) hk_pos
      have hq_le : d / k ≤ D / k := Nat.div_le_div_right hdD
      exact ⟨⟨hk_pos, hkD⟩, hq1, hq_le⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨d₁, k₁⟩
      rcases p₂ with ⟨d₂, k₂⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hk_eq, hq_eq⟩
      subst hk_eq
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have hd₁ : k₁ * (d₁ / k₁) = d₁ := Nat.mul_div_cancel' hp₁.2.1
      have hd₂ : k₁ * (d₂ / k₁) = d₂ := Nat.mul_div_cancel' hp₂.2.1
      have hd_eq : d₁ = d₂ := by rw [← hd₁, ← hd₂, hq_eq]
      subst hd_eq
      rfl
    · intro p hp
      rcases p with ⟨k, q⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨hk1, hkD⟩, hq1, hq_le⟩
      have hk_pos : 0 < k := by omega
      have hkq1 : 1 ≤ k * q := by nlinarith
      have hkqD : k * q ≤ D := by
        calc k * q ≤ k * (D / k) := Nat.mul_le_mul_left k hq_le
          _ ≤ D := Nat.mul_div_le D k
      refine ⟨⟨k * q, k⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨hkq1, hkqD⟩, dvd_mul_right k q, by omega⟩
      · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
        exact Nat.mul_div_cancel_left q hk_pos
  have hcast : (∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ)) =
      ∑ k ∈ Finset.Icc 1 D, ((D / k : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [hcast]
  calc ∑ k ∈ Finset.Icc 1 D, ((D / k : ℕ) : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 D, (D : ℝ) * ((1 : ℝ) / (k : ℝ)) := by
        apply Finset.sum_le_sum
        intro k hk
        simp only [Finset.mem_Icc] at hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        rw [mul_one_div, le_div_iff₀ hk_pos]
        exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le D k)
    _ = (D : ℝ) * ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (D : ℝ) * (Real.log (D : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le_log_add_one hD) (Nat.cast_nonneg D)

/-- Sum of rho d over odd squarefree d <= D is at most D * (log D + 1). -/
theorem sum_rho_oddSqf_le {D : ℕ} (hD : 1 ≤ D) :
    (∑ d ∈ oddSqfModuli D, (rho d : ℝ)) ≤ (D : ℝ) * (Real.log (D : ℝ) + 1) := by
  calc ∑ d ∈ oddSqfModuli D, (rho d : ℝ)
      ≤ ∑ d ∈ oddSqfModuli D, (d.divisors.card : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        simp only [oddSqfModuli, Finset.mem_filter] at hd
        exact_mod_cast rho_squarefree_le_divisors hd.2.2
    _ ≤ ∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro d hd
          simp only [oddSqfModuli, Finset.mem_filter] at hd
          exact hd.1
        · intro _ _ _; positivity
    _ ≤ (D : ℝ) * (Real.log (D : ℝ) + 1) := sum_divisors_card_le hD

/-- Sum of rho d / d over odd squarefree d <= D is at most (log D + 1)^2. -/
theorem sum_rho_div_oddSqf_le {D : ℕ} (hD : 1 ≤ D) :
    (∑ d ∈ oddSqfModuli D, (rho d : ℝ) / (d : ℝ)) ≤ (Real.log (D : ℝ) + 1) ^ 2 := by
  have h1 : (∑ d ∈ oddSqfModuli D, (rho d : ℝ) / (d : ℝ)) ≤
      ∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ) / (d : ℝ) := by
    calc ∑ d ∈ oddSqfModuli D, (rho d : ℝ) / (d : ℝ)
        ≤ ∑ d ∈ oddSqfModuli D, (d.divisors.card : ℝ) / (d : ℝ) := by
          apply Finset.sum_le_sum
          intro d hd
          simp only [oddSqfModuli, Finset.mem_filter] at hd
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast rho_squarefree_le_divisors hd.2.2) (Nat.cast_nonneg d)
      _ ≤ ∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ) / (d : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro d hd
            simp only [oddSqfModuli, Finset.mem_filter] at hd
            exact hd.1
          · intro _ _ _; positivity
  have h2 : (∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ) / (d : ℝ)) ≤
      (∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k : ℝ)) ^ 2 := by
    have hrew : (∑ d ∈ Finset.Icc 1 D, (d.divisors.card : ℝ) / (d : ℝ)) =
        ∑ d ∈ Finset.Icc 1 D, ∑ k ∈ d.divisors, (1 : ℝ) / (d : ℝ) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hrew, sq, Finset.sum_mul_sum]
    have hsigma : (∑ d ∈ Finset.Icc 1 D, ∑ k ∈ d.divisors, (1 : ℝ) / (d : ℝ)) =
        ∑ p ∈ (Finset.Icc 1 D).sigma (fun d => d.divisors), (1 : ℝ) / (p.1 : ℝ) := by
      rw [Finset.sum_sigma]
    have hprod : (∑ i ∈ Finset.Icc 1 D, ∑ j ∈ Finset.Icc 1 D,
          (1 : ℝ) / (i : ℝ) * ((1 : ℝ) / (j : ℝ))) =
        ∑ x ∈ (Finset.Icc 1 D) ×ˢ (Finset.Icc 1 D),
          ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ)) := by
      rw [Finset.sum_product]
    rw [hsigma, hprod]
    have hsub : ((Finset.Icc 1 D).sigma (fun d => d.divisors)).image
        (fun p : Σ _ : ℕ, ℕ => (p.2, p.1 / p.2)) ⊆
        (Finset.Icc 1 D) ×ˢ (Finset.Icc 1 D) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨d, k⟩, hdk, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hdk
      rcases hdk with ⟨⟨hd1, hdD⟩, hkd, _⟩
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkd (by omega)
      have hkD : k ≤ D := le_trans (Nat.le_of_dvd (by omega) hkd) hdD
      have hq1 : 1 ≤ d / k := Nat.div_pos (Nat.le_of_dvd (by omega) hkd) hk_pos
      have hqD : d / k ≤ D := le_trans (Nat.div_le_self d k) hdD
      simp only [Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hk_pos, hkD⟩, hq1, hqD⟩
    have hinj : Set.InjOn (fun p : Σ _ : ℕ, ℕ => (p.2, p.1 / p.2))
        (((Finset.Icc 1 D).sigma (fun d => d.divisors)) : Set (Σ _ : ℕ, ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨d₁, k₁⟩
      rcases p₂ with ⟨d₂, k₂⟩
      dsimp only at heq
      rcases Prod.mk.inj heq with ⟨hk_eq, hq_eq⟩
      subst hk_eq
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have hd₁ : k₁ * (d₁ / k₁) = d₁ := Nat.mul_div_cancel' hp₁.2.1
      have hd₂ : k₁ * (d₂ / k₁) = d₂ := Nat.mul_div_cancel' hp₂.2.1
      have hd_eq : d₁ = d₂ := by rw [← hd₁, ← hd₂, hq_eq]
      subst hd_eq
      rfl
    have hsum_eq : (∑ p ∈ (Finset.Icc 1 D).sigma (fun d => d.divisors), (1 : ℝ) / (p.1 : ℝ)) =
        ∑ x ∈ ((Finset.Icc 1 D).sigma (fun d => d.divisors)).image
          (fun p : Σ _ : ℕ, ℕ => (p.2, p.1 / p.2)),
          ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ)) := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro p hp
      rcases p with ⟨d, k⟩
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      have hmul : k * (d / k) = d := Nat.mul_div_cancel' hp.2.1
      have hmul_r : (k : ℝ) * ((d / k : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hmul
      rw [← hmul_r]
      ring
    rw [hsum_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hlog : 0 ≤ Real.log (D : ℝ) + 1 := by
    have h0 : (0 : ℝ) ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
    linarith
  have h3 : (∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k : ℝ)) ^ 2 ≤ (Real.log (D : ℝ) + 1) ^ 2 := by
    have hhar := harmonic_sum_le_log_add_one hD
    have hhar0 : 0 ≤ ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k : ℝ) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    nlinarith
  exact le_trans h1 (le_trans h2 h3)

/-- Sum of rho d / d over multiples of an odd prime p in oddSqfModuli D. -/
lemma sum_rho_div_oddSqf_mul_prime_le {D p : ℕ} (hD : 1 ≤ D) (hp : Nat.Prime p) :
    (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho d : ℝ) / (d : ℝ)) ≤
      (2 / (p : ℝ)) * (Real.log (D : ℝ) + 1) ^ 2 := by
  have hsub : ((oddSqfModuli D).filter (fun d => p ∣ d)).image (fun d => d / p) ⊆
      oddSqfModuli D := by
    intro d' hd'
    rcases Finset.mem_image.mp hd' with ⟨d, hd, rfl⟩
    simp only [Finset.mem_filter, oddSqfModuli, Finset.mem_Icc] at hd ⊢
    rcases hd with ⟨⟨⟨hd1, hdD⟩, hodd, hsqf⟩, hpd⟩
    have hd'_pos : 1 ≤ d / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
    have hd'_le : d / p ≤ D := le_trans (Nat.div_le_self d p) hdD
    have hmul : p * (d / p) = d := Nat.mul_div_cancel' hpd
    have hodd' : Odd (d / p) := by
      rcases Nat.even_or_odd (d / p) with hev | hod
      · exfalso
        have : Even d := by rw [← hmul]; exact hev.mul_left p
        exact (Nat.not_even_iff_odd.mpr hodd) this
      · exact hod
    have hsqf' : Squarefree (d / p) := by
      intro k hk
      exact hsqf k (hmul ▸ dvd_mul_of_dvd_right hk p)
    exact ⟨⟨hd'_pos, hd'_le⟩, hodd', hsqf'⟩
  have hinj : Set.InjOn (fun d => d / p)
      (((oddSqfModuli D).filter (fun d => p ∣ d)) : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
    have h1 := Nat.mul_div_cancel' hd₁.2
    have h2 := Nat.mul_div_cancel' hd₂.2
    rw [← h1, ← h2, heq]
  have hle_img : (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho d : ℝ) / (d : ℝ)) ≤
      (2 / (p : ℝ)) * ∑ d' ∈ ((oddSqfModuli D).filter (fun d => p ∣ d)).image (fun d => d / p),
        (rho d' : ℝ) / (d' : ℝ) := by
    rw [Finset.sum_image hinj, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    simp only [Finset.mem_filter, oddSqfModuli] at hd
    rcases hd with ⟨⟨_, _, hsqf⟩, hpd⟩
    have hmul : p * (d / p) = d := Nat.mul_div_cancel' hpd
    have hndvd : ¬ p ∣ (d / p) := by
      intro hpp
      have hp2 : p * p ∣ d := by
        rw [← hmul]
        exact mul_dvd_mul_left p hpp
      exact hp.not_isUnit (hsqf p hp2)
    have hcop : Nat.Coprime p (d / p) := hp.coprime_iff_not_dvd.mpr hndvd
    have hrho_mul : rho d = rho p * rho (d / p) := by
      nth_rw 1 [← hmul]
      exact rho_mul_of_coprime hcop
    have hrho_p : (rho p : ℝ) ≤ 2 := by exact_mod_cast rho_prime_le_two hp
    have hmul_r : (p : ℝ) * ((d / p : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hmul
    rw [hrho_mul, Nat.cast_mul, ← hmul_r]
    have hrewrite : (rho p : ℝ) * (rho (d / p) : ℝ) / ((p : ℝ) * ((d / p : ℕ) : ℝ)) =
        ((rho p : ℝ) / (p : ℝ)) * ((rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ)) := by ring
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hrho_p (Nat.cast_nonneg p)) (by positivity)
  calc (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho d : ℝ) / (d : ℝ))
      ≤ (2 / (p : ℝ)) * ∑ d' ∈ ((oddSqfModuli D).filter (fun d => p ∣ d)).image (fun d => d / p),
          (rho d' : ℝ) / (d' : ℝ) := hle_img
    _ ≤ (2 / (p : ℝ)) * ∑ d' ∈ oddSqfModuli D, (rho d' : ℝ) / (d' : ℝ) := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
          (by positivity)
    _ ≤ (2 / (p : ℝ)) * (Real.log (D : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_rho_div_oddSqf_le hD) (by positivity)

/-- Complete Type I averaged error bound over all odd squarefree d <= D. -/
theorem typeI_error_sum_bound (X : ℕ) {D : ℕ} (hD : 1 ≤ D) :
    (∑ d ∈ oddSqfModuli D,
      |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), repCount X n : ℕ) : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * mainTermA X|) ≤
      2 * (D : ℝ) * (Real.log (D : ℝ) + 1) * ((oddPrimesIn X).card : ℝ) +
        (Nat.sqrt X : ℝ) * (Real.log (D : ℝ) + 1) ^ 3 := by
  have h1 : (∑ d ∈ oddSqfModuli D,
      |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), repCount X n : ℕ) : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * mainTermA X|) ≤
      ∑ d ∈ oddSqfModuli D,
        (2 * (rho d : ℝ) * ((oddPrimesIn X).card : ℝ) +
          ((rho d : ℝ) / (d : ℝ)) *
            ∑ p ∈ (oddPrimesIn X).filter (fun p => p ∣ d), (maxEvenIdx X p : ℝ)) := by
    apply Finset.sum_le_sum
    intro d hd
    simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hd
    exact abs_sum_repCount_dvd_sub_main_le X (by omega) hd.2.1
  rw [Finset.sum_add_distrib] at h1
  have hterm1 : (∑ d ∈ oddSqfModuli D, 2 * (rho d : ℝ) * ((oddPrimesIn X).card : ℝ)) ≤
      2 * (D : ℝ) * (Real.log (D : ℝ) + 1) * ((oddPrimesIn X).card : ℝ) := by
    have hfac : (∑ d ∈ oddSqfModuli D, 2 * (rho d : ℝ) * ((oddPrimesIn X).card : ℝ)) =
        2 * ((oddPrimesIn X).card : ℝ) * ∑ d ∈ oddSqfModuli D, (rho d : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [hfac]
    have hrho := sum_rho_oddSqf_le hD
    have hcard0 : (0 : ℝ) ≤ 2 * ((oddPrimesIn X).card : ℝ) := by positivity
    nlinarith
  have hterm2 : (∑ d ∈ oddSqfModuli D, ((rho d : ℝ) / (d : ℝ)) *
        ∑ p ∈ (oddPrimesIn X).filter (fun p => p ∣ d), (maxEvenIdx X p : ℝ)) ≤
      (Nat.sqrt X : ℝ) * (Real.log (D : ℝ) + 1) ^ 3 := by
    have hswap : (∑ d ∈ oddSqfModuli D, ((rho d : ℝ) / (d : ℝ)) *
          ∑ p ∈ (oddPrimesIn X).filter (fun p => p ∣ d), (maxEvenIdx X p : ℝ)) =
        ∑ p ∈ oddPrimesIn X, (maxEvenIdx X p : ℝ) *
          ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho d : ℝ) / (d : ℝ) := by
      trans (∑ d ∈ oddSqfModuli D, ∑ p ∈ oddPrimesIn X,
        if p ∣ d then ((rho d : ℝ) / (d : ℝ)) * (maxEvenIdx X p : ℝ) else 0)
      · apply Finset.sum_congr rfl
        intro d _
        rw [Finset.mul_sum, Finset.sum_filter]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d _
        by_cases hpd : p ∣ d <;> simp [hpd, mul_comm]
    rw [hswap]
    have hsplit_p : (∑ p ∈ oddPrimesIn X, (maxEvenIdx X p : ℝ) *
          ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho d : ℝ) / (d : ℝ)) =
        ∑ p ∈ (oddPrimesIn X).filter (fun p => p ≤ D), (maxEvenIdx X p : ℝ) *
          ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho d : ℝ) / (d : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hnot
      simp only [Finset.mem_filter] at hnot
      have hpD : ¬ p ≤ D := fun hle => hnot ⟨hp, hle⟩
      have hempty : (oddSqfModuli D).filter (fun d => p ∣ d) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d hd hpd
        simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hd
        have hle : p ≤ d := Nat.le_of_dvd (by omega) hpd
        omega
      rw [hempty, Finset.sum_empty, mul_zero]
    rw [hsplit_p]
    have hbound_p : (∑ p ∈ (oddPrimesIn X).filter (fun p => p ≤ D), (maxEvenIdx X p : ℝ) *
          ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho d : ℝ) / (d : ℝ)) ≤
        ((Nat.sqrt X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) *
          ∑ p ∈ (oddPrimesIn X).filter (fun p => p ≤ D), (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      simp only [Finset.mem_filter, oddPrimesIn] at hp
      have hM : (maxEvenIdx X p : ℝ) ≤ (Nat.sqrt X : ℝ) / 2 := by
        have h1' : maxEvenIdx X p ≤ Nat.sqrt X / 2 := maxEvenIdx_le_sqrt_div_two X p
        have h2' : ((Nat.sqrt X / 2 : ℕ) : ℝ) ≤ (Nat.sqrt X : ℝ) / 2 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
          exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (Nat.sqrt X) 2)
        exact le_trans (by exact_mod_cast h1') h2'
      have hsum_d := sum_rho_div_oddSqf_mul_prime_le hD hp.1.2.1
      have hnonneg_d : 0 ≤ ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d),
          (rho d : ℝ) / (d : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
      calc (maxEvenIdx X p : ℝ) *
            ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho d : ℝ) / (d : ℝ)
          ≤ ((Nat.sqrt X : ℝ) / 2) * ((2 / (p : ℝ)) * (Real.log (D : ℝ) + 1) ^ 2) :=
            mul_le_mul hM hsum_d hnonneg_d (by positivity)
        _ = ((Nat.sqrt X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) * ((1 : ℝ) / (p : ℝ)) := by ring
    have hsub_p : (oddPrimesIn X).filter (fun p => p ≤ D) ⊆ Finset.Icc 1 D := by
      intro p hp
      simp only [Finset.mem_filter, oddPrimesIn, Finset.mem_Icc] at hp ⊢
      exact ⟨by omega, hp.2⟩
    have hhar_p : (∑ p ∈ (oddPrimesIn X).filter (fun p => p ≤ D), (1 : ℝ) / (p : ℝ)) ≤
        Real.log (D : ℝ) + 1 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_p (fun _ _ _ => by positivity))
        (harmonic_sum_le_log_add_one hD)
    calc (∑ p ∈ (oddPrimesIn X).filter (fun p => p ≤ D), (maxEvenIdx X p : ℝ) *
            ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho d : ℝ) / (d : ℝ))
        ≤ ((Nat.sqrt X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) *
            ∑ p ∈ (oddPrimesIn X).filter (fun p => p ≤ D), (1 : ℝ) / (p : ℝ) := hbound_p
      _ ≤ ((Nat.sqrt X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) * (Real.log (D : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hhar_p (by positivity)
      _ = (Nat.sqrt X : ℝ) * (Real.log (D : ℝ) + 1) ^ 3 := by ring
  linarith

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
