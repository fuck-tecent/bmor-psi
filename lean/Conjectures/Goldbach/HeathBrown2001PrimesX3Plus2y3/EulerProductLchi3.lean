import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.SingularSeriesConvergence

/-!
# Module 7C: Exact Euler Product of L(sigma, chi_3) and Regularized Convergence to sigma0

Proves the complete, elementary Euler product for the cubic Hecke L-function Lchi3Real(sigma)
for all sigma > 1 via exact single-prime Dirichlet sieving (reindexing n -> p*n and n -> p^2*n),
and establishes convergence of the regularized singular-series constant to sigma0 as sigma -> 1+.

Sections:
1. Exact prime-power recurrences for aReal (p^k) and vanishing on multiples of 2 and 3.
2. P-sifted cubic Dirichlet series Lchi3Sifted(P, sigma) and the exact single-prime sieving
   identity:
     Lchi3InvEulerFactor(p, sigma) * Lchi3Sifted(P, sigma) = Lchi3Sifted(insert p P, sigma).
3. Finite Euler product identity (prod_{p <= Y} Lchi3InvEulerFactor(p, sigma)) * Lchi3Real(sigma)
   = Lchi3Sifted(primeSet Y, sigma), convergence to (Lchi3Real sigma)^(-1) as Y -> infinity,
   and right-continuity of the regularized singular-series constant to sigma0 as sigma -> 1+.
-/

namespace HeathBrown2001

open Finset Filter Topology

/-! ## Section 1: Prime-Power Recurrences & Vanishing of aReal -/

/-- If 3 | n then aReal n = 0. -/
lemma aReal_of_three_dvd {n : ℕ} (hn : 3 ∣ n) : aReal n = 0 := by
  by_cases hn0 : n = 0
  · subst hn0; exact aReal_zero
  · set k := n.factorization 3
    have hk_pos : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd Nat.prime_three hn0 hn
    have hsplit : n = 3 ^ k * (n / 3 ^ k) :=
      (Nat.mul_div_cancel' (Nat.ordProj_dvd n 3)).symm
    have hcop : Nat.Coprime (3 ^ k) (n / 3 ^ k) :=
      Nat.coprime_ordCompl Nat.prime_three hn0 |>.pow_left k
    rw [hsplit, aReal_mul_of_coprime hcop, aReal_three_pow hk_pos, zero_mul]

/-- If 2 | n then aReal n = 0. -/
lemma aReal_of_two_dvd {n : ℕ} (hn : 2 ∣ n) : aReal n = 0 :=
  aReal_of_even (Nat.dvd_iff_mod_eq_zero.mp hn)

/-- For any prime p >= 5 with p = 2 mod 3, aReal p = 0 and aReal (p^(k+2)) = aReal (p^k). -/
lemma aReal_mod_three_eq_two_rec {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hmod : p % 3 = 2) :
    aReal p = 0 ∧ ∀ k : ℕ, aReal (p ^ (k + 2)) = aReal (p ^ k) := by
  have hp2 : p ≠ 2 := by omega
  have h := aReal_and_bNat_of_mod_three_eq_two hp hmod hp2
  constructor
  · simpa [pow_one] using (h 1).1 rfl |>.1
  · intro k
    by_cases hk : k % 2 = 0
    · have hk2 : (k + 2) % 2 = 0 := by omega
      rw [(h (k + 2)).2 hk2 |>.1, (h k).2 hk |>.1]
    · have hk1 : k % 2 = 1 := by omega
      have hk2 : (k + 2) % 2 = 1 := by omega
      rw [(h (k + 2)).1 hk2 |>.1, (h k).1 hk1 |>.1]

/-- For any prime p >= 5 with p = 1 mod 3, aReal satisfies the order-2 linear recurrence
    aReal (p^(k+2)) - aReal p * aReal (p^(k+1)) + aReal (p^k) = 0. -/
lemma aReal_mod_three_eq_one_rec {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) (k : ℕ) :
    aReal (p ^ (k + 2)) - aReal p * aReal (p ^ (k + 1)) + aReal (p ^ k) = 0 := by
  rcases (aReal_and_bNat_of_mod_three_eq_one hp hmod).2 with hlin | hper
  · have h1 : aReal p = 2 := by
      have h := hlin 1; simp only [pow_one] at h; norm_num at h; exact h
    rw [hlin (k + 2), hlin (k + 1), hlin k, h1]
    push_cast; ring
  · have h1 : aReal p = -1 := by simpa [pow_one] using hper 1
    rw [hper (k + 2), hper (k + 1), hper k, h1]
    have hmod3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod3 with h0 | h1' | h2
    · have ha : (k + 2) % 3 = 2 := by omega
      have hb : (k + 1) % 3 = 1 := by omega
      simp [h0, ha, hb]
    · have ha : (k + 2) % 3 = 0 := by omega
      have hb : (k + 1) % 3 = 2 := by omega
      simp [h1', ha, hb]
    · have ha : (k + 2) % 3 = 1 := by omega
      have hb : (k + 1) % 3 = 0 := by omega
      simp [h2, ha, hb]

/-- For any prime p >= 5 with p = 2 mod 3 and any n >= 1:
    - if p | n and not p^2 | n, then aReal n = 0;
    - for any m, aReal (p^2 * m) = aReal m. -/
lemma aReal_mod_three_eq_two_dvd {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hmod : p % 3 = 2) :
    (∀ n : ℕ, p ∣ n → ¬ p ^ 2 ∣ n → aReal n = 0) ∧
    (∀ m : ℕ, aReal (p ^ 2 * m) = aReal m) := by
  have ⟨hap0, hrec⟩ := aReal_mod_three_eq_two_rec hp hp5 hmod
  constructor
  · intro n hpn hnp2
    by_cases hn0 : n = 0
    · subst hn0; exact aReal_zero
    · rcases hpn with ⟨m, rfl⟩
      have hndvd : ¬ p ∣ m := fun h => hnp2 (by rw [sq]; exact mul_dvd_mul_left p h)
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hndvd
      rw [aReal_mul_of_coprime hcop, hap0, zero_mul]
  · intro m
    by_cases hm0 : m = 0
    · subst hm0; simp [aReal_zero]
    · set k := m.factorization p
      have hsplit : m = p ^ k * (m / p ^ k) := (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
      have hcop1 : Nat.Coprime (p ^ k) (m / p ^ k) :=
        (Nat.coprime_ordCompl hp hm0).pow_left k
      have hcop2 : Nat.Coprime (p ^ (k + 2)) (m / p ^ k) :=
        (Nat.coprime_ordCompl hp hm0).pow_left (k + 2)
      have hmul : p ^ 2 * m = p ^ (k + 2) * (m / p ^ k) := by
        conv_lhs => rw [hsplit]
        rw [← mul_assoc, ← pow_add, add_comm 2 k]
      rw [hmul, aReal_mul_of_coprime hcop2, hrec k, ← aReal_mul_of_coprime hcop1, ← hsplit]

/-- For any prime p >= 5 with p = 1 mod 3 and any m : ℕ,
    aReal (p^2 * m) - aReal p * aReal (p * m) + aReal m = 0. -/
lemma aReal_mod_three_eq_one_mul_rec {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) (m : ℕ) :
    aReal (p ^ 2 * m) - aReal p * aReal (p * m) + aReal m = 0 := by
  by_cases hm0 : m = 0
  · subst hm0; simp [aReal_zero]
  · set k := m.factorization p
    have hsplit : m = p ^ k * (m / p ^ k) := (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
    have hcop0 : Nat.Coprime (p ^ k) (m / p ^ k) := (Nat.coprime_ordCompl hp hm0).pow_left k
    have hcop1 : Nat.Coprime (p ^ (k + 1)) (m / p ^ k) := (Nat.coprime_ordCompl hp hm0).pow_left (k + 1)
    have hcop2 : Nat.Coprime (p ^ (k + 2)) (m / p ^ k) := (Nat.coprime_ordCompl hp hm0).pow_left (k + 2)
    have hm1 : p * m = p ^ (k + 1) * (m / p ^ k) := by
      conv_lhs => rw [hsplit]
      rw [← mul_assoc, pow_succ', mul_comm p (p ^ k)]
    have hm2 : p ^ 2 * m = p ^ (k + 2) * (m / p ^ k) := by
      conv_lhs => rw [hsplit]
      rw [← mul_assoc, ← pow_add, add_comm 2 k]
    rw [hm2, hm1, aReal_mul_of_coprime hcop2, aReal_mul_of_coprime hcop1]
    conv_lhs => arg 2; rw [hsplit, aReal_mul_of_coprime hcop0]
    have hrec := aReal_mod_three_eq_one_rec hp hmod k
    linear_combination aReal (m / p ^ k) * hrec

/-! ## Section 2: P-Sifted Cubic Dirichlet Series & Exact Single-Prime Sieving -/

/-- General term aReal n / n^sigma (0 at n = 0). -/
noncomputable def aRealTerm (σ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else aReal n / (n : ℝ) ^ σ

/-- Summability of aRealTerm sigma for all sigma > 1. -/
lemma summable_aRealTerm {σ : ℝ} (hσ : 1 < σ) : Summable (aRealTerm σ) := by
  have h1 := summable_aReal_div_rpow hσ
  have hshift : Summable (fun n : ℕ => aRealTerm σ (n + 1)) := by
    refine h1.congr (fun n => ?_)
    simp [aRealTerm]
  exact (summable_nat_add_iff 1).mp hshift

/-- Lchi3Real sigma equals sum'_n aRealTerm sigma n for sigma > 1. -/
lemma Lchi3Real_eq_tsum_aRealTerm {σ : ℝ} (hσ : 1 < σ) :
    Lchi3Real σ = ∑' n : ℕ, aRealTerm σ n := by
  rw [Lchi3Real_eq_tsum hσ]
  have hsum := summable_aRealTerm hσ
  rw [← hsum.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, aRealTerm, ↓reduceIte, zero_add]
  refine tsum_congr (fun n => ?_)
  simp

/-- P-sifted cubic Dirichlet series: sum over n coprime to all primes p in P. -/
noncomputable def Lchi3Sifted (P : Finset ℕ) (σ : ℝ) : ℝ :=
  ∑' n : ℕ, if (∀ p ∈ P, ¬ p ∣ n) then aRealTerm σ n else 0

lemma summable_Lchi3Sifted (P : Finset ℕ) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => if (∀ p ∈ P, ¬ p ∣ n) then aRealTerm σ n else 0) := by
  refine Summable.of_norm_bounded (summable_aRealTerm hσ).norm (fun n => ?_)
  split_ifs
  · exact le_rfl
  · simp

lemma Lchi3Sifted_empty {σ : ℝ} (hσ : 1 < σ) :
    Lchi3Sifted ∅ σ = Lchi3Real σ := by
  unfold Lchi3Sifted
  rw [Lchi3Real_eq_tsum_aRealTerm hσ]
  simp

/-- Helper: reindexing a tsum over multiples of k >= 1. -/
lemma tsum_mul_reindexed {f : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hzero : ∀ n, ¬ k ∣ n → f n = 0) :
    ∑' n : ℕ, f n = ∑' m : ℕ, f (k * m) := by
  refine (Function.Injective.tsum_eq (f := f) (g := fun m => k * m)
    (mul_right_injective₀ (by omega)) ?_).symm
  intro n hn
  by_contra hnot
  have hnd : ¬ k ∣ n := by rintro ⟨m, rfl⟩; exact hnot ⟨m, rfl⟩
  exact hn (hzero n hnd)

/-- Exact single-prime sieving identity for sigma > 1:
    for any finite set P of primes and any prime p not in P,
      Lchi3InvEulerFactor p sigma * Lchi3Sifted P sigma = Lchi3Sifted (insert p P) sigma. -/
theorem Lchi3InvEulerFactor_mul_sifted {P : Finset ℕ} {p : ℕ} {σ : ℝ}
    (hσ : 1 < σ) (hP : ∀ q ∈ P, q.Prime) (hp : p.Prime) (hpP : p ∉ P) :
    Lchi3InvEulerFactor p σ * Lchi3Sifted P σ = Lchi3Sifted (insert p P) σ := by
  let g : ℕ → ℝ := fun n => if (∀ q ∈ P, ¬ q ∣ n) then aRealTerm σ n else 0
  have hg_sum : Summable g := summable_Lchi3Sifted P hσ
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  -- Note: for any q in P, q != p so q | p * m <-> q | m and q | p^2 * m <-> q | m.
  have hcop_P : ∀ q ∈ P, Nat.Coprime q p := by
    intro q hq
    have hq_prime : q.Prime := hP q hq
    have hne : q ≠ p := fun h => hpP (h ▸ hq)
    exact (Nat.coprime_primes hq_prime hp).mpr hne
  have hcond_mul : ∀ m : ℕ, (∀ q ∈ P, ¬ q ∣ p * m) ↔ (∀ q ∈ P, ¬ q ∣ m) := by
    intro m
    refine ⟨fun h q hq hqm => h q hq (dvd_mul_of_dvd_right hqm p), fun h q hq hqpm => ?_⟩
    exact h q hq ((hcop_P q hq).dvd_of_dvd_mul_left hqpm)
  have hcond_mul2 : ∀ m : ℕ, (∀ q ∈ P, ¬ q ∣ p ^ 2 * m) ↔ (∀ q ∈ P, ¬ q ∣ m) := by
    intro m
    refine ⟨fun h q hq hqm => h q hq (dvd_mul_of_dvd_right hqm (p ^ 2)), fun h q hq hqpm => ?_⟩
    exact h q hq (((hcop_P q hq).pow_right 2).dvd_of_dvd_mul_left hqpm)
  by_cases hp5 : 5 ≤ p
  · have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
      have hnd3 : ¬ 3 ∣ p := by
        intro hd; rcases (Nat.dvd_prime hp).mp hd with h1 | h3 <;> omega
      omega
    unfold Lchi3InvEulerFactor
    simp only [hp, hp5, and_self, ↓reduceIte]
    rcases hmod3 with hmod1 | hmod2
    · -- Case 1: p >= 5, p = 1 mod 3.
      have hne2 : ¬ p % 3 = 2 := by omega
      simp only [hne2, ↓reduceIte]
      -- Express (1 - a(p)/p^σ + 1/p^(2σ)) * sum' g as sum' (g - g1 + g2).
      let g1 : ℕ → ℝ := fun n => if p ∣ n then (aReal p / (p : ℝ) ^ σ) * g (n / p) else 0
      let g2 : ℕ → ℝ := fun n => if p ^ 2 ∣ n then (1 / (p : ℝ) ^ (2 * σ)) * g (n / p ^ 2) else 0
      have hg1_eq : ∑' n : ℕ, g1 n = (aReal p / (p : ℝ) ^ σ) * ∑' m : ℕ, g m := by
        rw [tsum_mul_reindexed hp.pos (fun n hn => by simp [g1, hn]), ← tsum_mul_left]
        refine tsum_congr (fun m => ?_)
        simp [g1, Nat.mul_div_cancel_left m hp.pos]
      have hg2_eq : ∑' n : ℕ, g2 n = (1 / (p : ℝ) ^ (2 * σ)) * ∑' m : ℕ, g m := by
        rw [tsum_mul_reindexed (pow_pos hp.pos 2) (fun n hn => by simp [g2, hn]), ← tsum_mul_left]
        refine tsum_congr (fun m => ?_)
        simp [g2, Nat.mul_div_cancel_left m (pow_pos hp.pos 2)]
      have hg1_sum : Summable g1 := by
        have hcomp : Summable (fun m : ℕ => g1 (p * m)) := by
          have heq : (fun m : ℕ => g1 (p * m)) = (fun m : ℕ => (aReal p / (p : ℝ) ^ σ) * g m) := by
            ext m; simp [g1, Nat.mul_div_cancel_left m hp.pos]
          rw [heq]; exact hg_sum.mul_left _
        rw [← Function.Injective.summable_iff (mul_right_injective₀ hp.ne_zero)
          (fun n hn => by
            have hnd : ¬ p ∣ n := by rintro ⟨m, rfl⟩; exact hn ⟨m, rfl⟩
            simp [g1, hnd])]
        exact hcomp
      have hg2_sum : Summable g2 := by
        have hcomp : Summable (fun m : ℕ => g2 (p ^ 2 * m)) := by
          have heq : (fun m : ℕ => g2 (p ^ 2 * m)) = (fun m : ℕ => (1 / (p : ℝ) ^ (2 * σ)) * g m) := by
            ext m; simp [g2, Nat.mul_div_cancel_left m (pow_pos hp.pos 2)]
          rw [heq]; exact hg_sum.mul_left _
        rw [← Function.Injective.summable_iff (mul_right_injective₀ (pow_ne_zero 2 hp.ne_zero))
          (fun n hn => by
            have hnd : ¬ p ^ 2 ∣ n := by rintro ⟨m, rfl⟩; exact hn ⟨m, rfl⟩
            simp [g2, hnd])]
        exact hcomp
      change (1 - aReal p / (p : ℝ) ^ σ + 1 / (p : ℝ) ^ (2 * σ)) * (∑' n : ℕ, g n) =
        Lchi3Sifted (insert p P) σ
      have hlin : (1 - aReal p / (p : ℝ) ^ σ + 1 / (p : ℝ) ^ (2 * σ)) * (∑' n : ℕ, g n) =
          (∑' n : ℕ, g n) - (∑' n : ℕ, g1 n) + (∑' n : ℕ, g2 n) := by
        rw [hg1_eq, hg2_eq]; ring
      rw [hlin, ← hg_sum.tsum_sub hg1_sum, ← (hg_sum.sub hg1_sum).tsum_add hg2_sum]
      unfold Lchi3Sifted
      refine tsum_congr (fun n => ?_)
      by_cases hpn : p ∣ n
      · have hnot_ins : ¬ ∀ q ∈ insert p P, ¬ q ∣ n := fun h => h p (Finset.mem_insert_self p P) hpn
        simp only [hnot_ins, ↓reduceIte]
        by_cases hp2n : p ^ 2 ∣ n
        · rcases hp2n with ⟨m, rfl⟩
          have hdiv1 : p ^ 2 * m / p = p * m := by
            rw [sq, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
          have hdiv2 : p ^ 2 * m / p ^ 2 = m := Nat.mul_div_cancel_left m (pow_pos hp.pos 2)
          have hpm_dvd : p ∣ p ^ 2 * m := dvd_trans (dvd_pow_self p (by norm_num)) (dvd_mul_right _ _)
          have hp2m_dvd : p ^ 2 ∣ p ^ 2 * m := dvd_mul_right _ _
          simp only [g1, g2, hpm_dvd, hp2m_dvd, ↓reduceIte, hdiv1, hdiv2]
          by_cases hP_m : ∀ q ∈ P, ¬ q ∣ m
          · have hP_pm : ∀ q ∈ P, ¬ q ∣ p * m := (hcond_mul m).mpr hP_m
            have hP_p2m : ∀ q ∈ P, ¬ q ∣ p ^ 2 * m := (hcond_mul2 m).mpr hP_m
            dsimp only [g]
            rw [ite_eq_left hP_p2m, ite_eq_left hP_pm, ite_eq_left hP_m]
            by_cases hm0 : m = 0
            · subst hm0; simp [aRealTerm]
            · have hpm0 : p * m ≠ 0 := mul_ne_zero hp.ne_zero hm0
              have hp2m0 : p ^ 2 * m ≠ 0 := mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hm0
              simp only [aRealTerm, hm0, hpm0, hp2m0, ↓reduceIte]
              have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
              have hrpow1 : ((p * m : ℕ) : ℝ) ^ σ = (p : ℝ) ^ σ * (m : ℝ) ^ σ := by
                push_cast; exact Real.mul_rpow hp_pos.le hm_pos.le
              have hrpow2 : ((p ^ 2 * m : ℕ) : ℝ) ^ σ = (p : ℝ) ^ (2 * σ) * (m : ℝ) ^ σ := by
                push_cast
                rw [Real.mul_rpow (sq_nonneg _) hm_pos.le, ← Real.rpow_natCast (p : ℝ) 2,
                  ← Real.rpow_mul hp_pos.le]
                norm_num
              have hps2 : (p : ℝ) ^ (2 * σ) = (p : ℝ) ^ σ * (p : ℝ) ^ σ := by
                rw [← Real.rpow_add hp_pos]; ring_nf
              rw [hrpow1, hrpow2, hps2]
              have hrec := aReal_mod_three_eq_one_mul_rec hp hmod1 m
              have hcomb : aReal (p ^ 2 * m) / ((p : ℝ) ^ σ * (p : ℝ) ^ σ * (m : ℝ) ^ σ) -
                  aReal p / (p : ℝ) ^ σ * (aReal (p * m) / ((p : ℝ) ^ σ * (m : ℝ) ^ σ)) +
                  1 / ((p : ℝ) ^ σ * (p : ℝ) ^ σ) * (aReal m / (m : ℝ) ^ σ) =
                  (aReal (p ^ 2 * m) - aReal p * aReal (p * m) + aReal m) /
                    ((p : ℝ) ^ σ * (p : ℝ) ^ σ * (m : ℝ) ^ σ) := by
                field_simp [(Real.rpow_pos_of_pos hp_pos σ).ne',
                  (Real.rpow_pos_of_pos hm_pos σ).ne']
              rw [hcomb, hrec, zero_div]
          · have hP_pm : ¬ ∀ q ∈ P, ¬ q ∣ p * m := mt (hcond_mul m).mp hP_m
            have hP_p2m : ¬ ∀ q ∈ P, ¬ q ∣ p ^ 2 * m := mt (hcond_mul2 m).mp hP_m
            dsimp only [g]
            rw [ite_eq_right hP_p2m, ite_eq_right hP_pm, ite_eq_right hP_m]
            ring
        · -- p | n but not p^2 | n: write n = p * m with p ∤ m.
          rcases hpn with ⟨m, rfl⟩
          have hndvd_m : ¬ p ∣ m := fun h => hp2n (by rw [sq]; exact mul_dvd_mul_left p h)
          have hcop_pm : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hndvd_m
          simp only [g1, g2, dvd_mul_right p m, hp2n, ↓reduceIte,
            Nat.mul_div_cancel_left m hp.pos, add_zero]
          by_cases hP_m : ∀ q ∈ P, ¬ q ∣ m
          · have hP_pm : ∀ q ∈ P, ¬ q ∣ p * m := (hcond_mul m).mpr hP_m
            dsimp only [g]
            rw [ite_eq_left hP_pm, ite_eq_left hP_m]
            by_cases hm0 : m = 0
            · subst hm0; simp [aRealTerm]
            · have hpm0 : p * m ≠ 0 := mul_ne_zero hp.ne_zero hm0
              simp only [aRealTerm, hm0, hpm0, ↓reduceIte]
              have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
              rw [aReal_mul_of_coprime hcop_pm]
              have hrpow1 : ((p * m : ℕ) : ℝ) ^ σ = (p : ℝ) ^ σ * (m : ℝ) ^ σ := by
                push_cast; exact Real.mul_rpow hp_pos.le hm_pos.le
              rw [hrpow1]; ring
          · have hP_pm : ¬ ∀ q ∈ P, ¬ q ∣ p * m := mt (hcond_mul m).mp hP_m
            dsimp only [g]
            rw [ite_eq_right hP_pm, ite_eq_right hP_m]
            ring
      · -- p ∤ n: g1 n = 0, g2 n = 0, and insert p P condition matches P condition.
        have hnp2 : ¬ p ^ 2 ∣ n := fun h => hpn (dvd_trans (dvd_pow_self p (by norm_num)) h)
        have hins_iff : (∀ q ∈ insert p P, ¬ q ∣ n) ↔ (∀ q ∈ P, ¬ q ∣ n) := by
          simp [hpn]
        simp only [g, g1, g2, hpn, hnp2, hins_iff, ↓reduceIte, sub_zero, add_zero]
    · -- Case 2: p >= 5, p = 2 mod 3.
      simp only [hmod2, ↓reduceIte]
      let g2 : ℕ → ℝ := fun n => if p ^ 2 ∣ n then (1 / (p : ℝ) ^ (2 * σ)) * g (n / p ^ 2) else 0
      have hg2_eq : ∑' n : ℕ, g2 n = (1 / (p : ℝ) ^ (2 * σ)) * ∑' m : ℕ, g m := by
        rw [tsum_mul_reindexed (pow_pos hp.pos 2) (fun n hn => by simp [g2, hn]), ← tsum_mul_left]
        refine tsum_congr (fun m => ?_)
        simp [g2, Nat.mul_div_cancel_left m (pow_pos hp.pos 2)]
      have hg2_sum : Summable g2 := by
        have hcomp : Summable (fun m : ℕ => g2 (p ^ 2 * m)) := by
          have heq : (fun m : ℕ => g2 (p ^ 2 * m)) = (fun m : ℕ => (1 / (p : ℝ) ^ (2 * σ)) * g m) := by
            ext m; simp [g2, Nat.mul_div_cancel_left m (pow_pos hp.pos 2)]
          rw [heq]; exact hg_sum.mul_left _
        rw [← Function.Injective.summable_iff (mul_right_injective₀ (pow_ne_zero 2 hp.ne_zero))
          (fun n hn => by
            have hnd : ¬ p ^ 2 ∣ n := by rintro ⟨m, rfl⟩; exact hn ⟨m, rfl⟩
            simp [g2, hnd])]
        exact hcomp
      change (1 - 1 / (p : ℝ) ^ (2 * σ)) * (∑' n : ℕ, g n) = Lchi3Sifted (insert p P) σ
      have hlin : (1 - 1 / (p : ℝ) ^ (2 * σ)) * (∑' n : ℕ, g n) =
          (∑' n : ℕ, g n) - (∑' n : ℕ, g2 n) := by
        rw [hg2_eq]; ring
      rw [hlin, ← hg_sum.tsum_sub hg2_sum]
      unfold Lchi3Sifted
      have ⟨hmod2_zero, hmod2_mul⟩ := aReal_mod_three_eq_two_dvd hp hp5 hmod2
      refine tsum_congr (fun n => ?_)
      by_cases hpn : p ∣ n
      · have hnot_ins : ¬ ∀ q ∈ insert p P, ¬ q ∣ n := fun h => h p (Finset.mem_insert_self p P) hpn
        simp only [hnot_ins, ↓reduceIte]
        by_cases hp2n : p ^ 2 ∣ n
        · rcases hp2n with ⟨m, rfl⟩
          simp only [g2, dvd_mul_right (p ^ 2) m, ↓reduceIte,
            Nat.mul_div_cancel_left m (pow_pos hp.pos 2)]
          by_cases hP_m : ∀ q ∈ P, ¬ q ∣ m
          · have hP_p2m : ∀ q ∈ P, ¬ q ∣ p ^ 2 * m := (hcond_mul2 m).mpr hP_m
            dsimp only [g]
            rw [ite_eq_left hP_p2m, ite_eq_left hP_m]
            by_cases hm0 : m = 0
            · subst hm0; simp [aRealTerm]
            · have hp2m0 : p ^ 2 * m ≠ 0 := mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hm0
              simp only [aRealTerm, hm0, hp2m0, ↓reduceIte]
              have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
              have hrpow2 : ((p ^ 2 * m : ℕ) : ℝ) ^ σ = (p : ℝ) ^ (2 * σ) * (m : ℝ) ^ σ := by
                push_cast
                rw [Real.mul_rpow (sq_nonneg _) hm_pos.le, ← Real.rpow_natCast (p : ℝ) 2,
                  ← Real.rpow_mul hp_pos.le]
                norm_num
              rw [hmod2_mul m, hrpow2]; ring
          · have hP_p2m : ¬ ∀ q ∈ P, ¬ q ∣ p ^ 2 * m := mt (hcond_mul2 m).mp hP_m
            dsimp only [g]
            rw [ite_eq_right hP_p2m, ite_eq_right hP_m]
            ring
        · simp only [g2, hp2n, ↓reduceIte, sub_zero]
          dsimp [g]
          split_ifs
          · simp [aRealTerm, hmod2_zero n hpn hp2n]
          · rfl
      · have hnp2 : ¬ p ^ 2 ∣ n := fun h => hpn (dvd_trans (dvd_pow_self p (by norm_num)) h)
        have hins_iff : (∀ q ∈ insert p P, ¬ q ∣ n) ↔ (∀ q ∈ P, ¬ q ∣ n) := by simp [hpn]
        simp only [g, g2, hnp2, hins_iff, ↓reduceIte, sub_zero]
  · -- Case 3: p = 2 or p = 3. Lchi3InvEulerFactor p σ = 1 and aReal n = 0 whenever p | n.
    have hp_cases : p = 2 ∨ p = 3 := by
      have h2 := hp.two_le
      have hne4 : p ≠ 4 := fun h => by subst h; norm_num at hp
      omega
    have hnot5 : ¬ (p.Prime ∧ 5 ≤ p) := fun h => hp5 h.2
    unfold Lchi3InvEulerFactor Lchi3Sifted
    simp only [hnot5, ↓reduceIte, one_mul]
    refine tsum_congr (fun n => ?_)
    by_cases hpn : p ∣ n
    · have hnot_ins : ¬ ∀ q ∈ insert p P, ¬ q ∣ n := fun h => h p (Finset.mem_insert_self p P) hpn
      simp only [hnot_ins, ↓reduceIte]
      split_ifs
      · have hzero : aReal n = 0 := by
          rcases hp_cases with rfl | rfl
          · exact aReal_of_two_dvd hpn
          · exact aReal_of_three_dvd hpn
        simp [aRealTerm, hzero]
      · rfl
    · simp [hpn]

/-! ## Section 3: Finite Euler Product Identity & Convergence to sigma0 -/

/-- Finite Euler product identity for Lchi3Real sigma (sigma > 1) over any finite set P of primes:
      (prod_{p in P} Lchi3InvEulerFactor p sigma) * Lchi3Real sigma = Lchi3Sifted P sigma. -/
theorem prod_Lchi3InvEulerFactor_mul_Lchi3Real (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {σ : ℝ} (hσ : 1 < σ) :
    (∏ p ∈ P, Lchi3InvEulerFactor p σ) * Lchi3Real σ = Lchi3Sifted P σ := by
  induction P using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, one_mul, Lchi3Sifted_empty hσ]
  | insert p s hps ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps, mul_assoc, ih hs]
    exact Lchi3InvEulerFactor_mul_sifted hσ hs hp hps

/-- For every sigma > 1, Lchi3Sifted (primeSet Y) sigma -> 1 as Y -> infinity. -/
theorem tendsto_Lchi3Sifted_primeSet {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (fun Y : ℕ => Lchi3Sifted (primeSet Y) σ) atTop (nhds 1) := by
  -- Bound |Lchi3Sifted (primeSet Y) σ - 1| <= sum'_{k} bNat (k + Y + 1) / (k + Y + 1)^σ -> 0.
  let bTerm : ℕ → ℝ := fun n => if n = 0 then 0 else (bNat n : ℝ) / (n : ℝ) ^ σ
  have hb_sum : Summable bTerm := by
    have hZ := summable_Z6Real hσ
    have hshift : Summable (fun n : ℕ => bTerm (n + 1)) := by
      refine Summable.of_norm_bounded hZ.norm (fun n => ?_)
      simp only [bTerm, Nat.succ_ne_zero, ↓reduceIte, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (bNat (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ σ)]
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ σ := by positivity
      have hge1 : (1 : ℝ) ≤ (bNat (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ σ → True := fun _ => trivial
      -- Wait: Z6Real uses (bNat (n+1) : ℝ) / ((n : ℝ) + 1)^σ directly!
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
      rw [hcast]
      exact le_abs_self _
    exact (summable_nat_add_iff 1).mp hshift
  have htail_tendsto : Tendsto (fun Y : ℕ => ∑' k : ℕ, bTerm (k + (Y + 1))) atTop (nhds 0) := by
    have heq : ∀ Y : ℕ, (∑' k : ℕ, bTerm (k + (Y + 1))) =
        (∑' k : ℕ, bTerm k) - ∑ k ∈ Finset.range (Y + 1), bTerm k := by
      intro Y
      linarith [hb_sum.sum_add_tsum_nat_add (Y + 1)]
    simp_rw [heq]
    have hlim := hb_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    simpa using (tendsto_const_nhds (x := ∑' k : ℕ, bTerm k)).sub hlim
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Y₀, hY₀⟩ := (Metric.tendsto_atTop.mp htail_tendsto) ε hε
  refine ⟨max 1 Y₀, fun Y hY => ?_⟩
  have hY1 : 1 ≤ Y := le_trans (le_max_left _ _) hY
  have hYY₀ : Y₀ ≤ Y := le_trans (le_max_right _ _) hY
  rw [Real.dist_eq]
  let h : ℕ → ℝ := fun n => if (∀ p ∈ primeSet Y, ¬ p ∣ n) then aRealTerm σ n else 0
  have hh_sum : Summable h := summable_Lchi3Sifted (primeSet Y) hσ
  have hsplit : Lchi3Sifted (primeSet Y) σ =
      (∑ n ∈ Finset.range (Y + 1), h n) + ∑' k : ℕ, h (k + (Y + 1)) :=
    (hh_sum.sum_add_tsum_nat_add (Y + 1)).symm
  -- In range (Y + 1), ONLY n = 1 contributes (giving 1); n = 0 has aReal 0 = 0,
  -- and any 2 <= n <= Y has a prime factor p <= n <= Y in primeSet Y!
  have hhead : ∑ n ∈ Finset.range (Y + 1), h n = 1 := by
    have h1mem : 1 ∈ Finset.range (Y + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 1]
    · have h1not : 1 ∉ primeSet Y := fun h1 => (Finset.mem_filter.mp h1).2.ne_one rfl
      simp [h, aRealTerm, aReal_one, h1not]
    · intro n hn hn1
      by_cases hn0 : n = 0
      · subst hn0; simp [h, aRealTerm]
      · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
        have hp_le : p ≤ Y := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn)
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
        have hpmem : p ∈ primeSet Y :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hp_le⟩, hp⟩
        have hnot : ¬ ∀ q ∈ primeSet Y, ¬ q ∣ n := fun hc => hc p hpmem hpn
        simp [h, hnot]
    · intro hnot; exact absurd h1mem hnot
  rw [hsplit, hhead, add_sub_cancel_left]
  have hh_shift : Summable (fun k : ℕ => h (k + (Y + 1))) :=
    (summable_nat_add_iff (Y + 1)).mpr hh_sum
  have hb_shift : Summable (fun k : ℕ => bTerm (k + (Y + 1))) :=
    (summable_nat_add_iff (Y + 1)).mpr hb_sum
  have hbound : |∑' k : ℕ, h (k + (Y + 1))| ≤ ∑' k : ℕ, bTerm (k + (Y + 1)) := by
    calc |∑' k : ℕ, h (k + (Y + 1))|
        ≤ ∑' k : ℕ, |h (k + (Y + 1))| := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hh_shift.norm
      _ ≤ ∑' k : ℕ, bTerm (k + (Y + 1)) := by
          refine Summable.tsum_le_tsum (fun k => ?_) hh_shift.abs hb_shift
          dsimp [h, bTerm, aRealTerm]
          by_cases hc : ∀ p ∈ primeSet Y, ¬ p ∣ (k + (Y + 1))
          · rw [ite_eq_left hc, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
            exact div_le_div_of_nonneg_right (abs_aReal_le_bNat _)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          · rw [ite_eq_right hc, abs_zero]
            positivity
  have hY_lt := hY₀ Y hYY₀
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun k => by
    dsimp [bTerm]
    positivity))] at hY_lt
  linarith

/-- For every sigma > 1, Lchi3Real sigma != 0 (in fact strictly positive via Z6Real * L^2 >= 1). -/
lemma Lchi3Real_ne_zero_of_gt_one {σ : ℝ} (hσ : 1 < σ) : Lchi3Real σ ≠ 0 := by
  intro h0
  have hge := Z6Real_mul_Lchi3Real_sq_ge_one hσ
  rw [h0] at hge
  norm_num at hge

/-- Main Euler Product Convergence Theorem for sigma > 1:
    prod_{p <= Y} Lchi3InvEulerFactor p sigma -> (Lchi3Real sigma)^(-1) as Y -> infinity. -/
theorem tendsto_prod_Lchi3InvEulerFactor {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (fun Y : ℕ => ∏ p ∈ primeSet Y, Lchi3InvEulerFactor p σ)
      atTop (nhds (Lchi3Real σ)⁻¹) := by
  have hne : Lchi3Real σ ≠ 0 := Lchi3Real_ne_zero_of_gt_one hσ
  have heq : ∀ Y : ℕ, (∏ p ∈ primeSet Y, Lchi3InvEulerFactor p σ) =
      Lchi3Sifted (primeSet Y) σ * (Lchi3Real σ)⁻¹ := by
    intro Y
    have h := prod_Lchi3InvEulerFactor_mul_Lchi3Real (primeSet Y)
      (fun p hp => (Finset.mem_filter.mp hp).2) hσ
    rw [← h, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  simp_rw [heq]
  simpa using (tendsto_Lchi3Sifted_primeSet hσ).mul_const (Lchi3Real σ)⁻¹

/-- Regularized singular series constant at sigma >= 1. -/
noncomputable def sigma0Reg (σ : ℝ) : ℝ :=
  (Lchi3Real σ)⁻¹ * Real.exp (∑' p : ℕ, Real.log (eulerCorrection p))

lemma sigma0Reg_one : sigma0Reg 1 = sigma0 := rfl

/-- For every sigma > 1, the finite regularized singular-series Euler product converges to
    sigma0Reg sigma as Y -> infinity. -/
theorem tendsto_prod_sigma0Reg {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (fun Y : ℕ =>
        (∏ p ∈ primeSet Y, Lchi3InvEulerFactor p σ) * (∏ p ∈ primeSet Y, eulerCorrection p))
      atTop (nhds (sigma0Reg σ)) :=
  (tendsto_prod_Lchi3InvEulerFactor hσ).mul tendsto_prod_eulerCorrection

/-- Right-continuity of sigma0Reg at sigma = 1: sigma0Reg sigma -> sigma0 as sigma -> 1+. -/
theorem tendsto_sigma0Reg_at_one :
    Tendsto sigma0Reg (nhdsWithin 1 (Set.Ioi 1)) (nhds sigma0) := by
  obtain ⟨M, hM_pos, hLip⟩ := Lchi3Real_lipschitz_on_Icc
  have hcont_L : Tendsto Lchi3Real (nhdsWithin 1 (Set.Ioi 1)) (nhds (Lchi3Real 1)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min 1 (ε / M), lt_min (by norm_num) (div_pos hε hM_pos), fun σ hσ hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hσ1 : 1 < σ := hσ
    have hσ10 : σ ≤ 10 := by
      have : |σ - 1| < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
      linarith [(abs_lt.mp this).2]
    have hmem_σ : σ ∈ Set.Icc (1 : ℝ) 10 := ⟨hσ1.le, hσ10⟩
    have hmem_1 : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 10 := ⟨le_rfl, by norm_num⟩
    calc |Lchi3Real σ - Lchi3Real 1| ≤ M * |σ - 1| := hLip σ hmem_σ 1 hmem_1
      _ < M * (ε / M) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hdist (min_le_right _ _)) hM_pos
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  have hinv : Tendsto (fun σ => (Lchi3Real σ)⁻¹) (nhdsWithin 1 (Set.Ioi 1)) (nhds (Lchi3Real 1)⁻¹) :=
    hcont_L.inv₀ Lchi3Real_one_pos.ne'
  exact hinv.mul_const _

end HeathBrown2001
