import Mathlib

/-!
# Elementary Totient Sum Asymptotics for Montgomery (1970)

Establishes the finite-constant asymptotics for `k / φ(k)`, `k^2 / φ(k)`, and `1 / φ(k)`
expressed in terms of the finite constant `c0 N = ∑_{d=1}^N μ(d)^2 / (d * φ(d))`.
-/

namespace Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptoticAux
noncomputable section

open Finset
open scoped BigOperators Classical

def sqfreeWeight (d : ℕ) : ℝ :=
  if Squarefree d then (1 : ℝ) / (d.totient : ℝ) else 0

lemma sqfreeWeight_nonneg (d : ℕ) : 0 ≤ sqfreeWeight d := by
  unfold sqfreeWeight
  split_ifs <;> positivity

lemma sqfreeWeight_le_inv_totient (d : ℕ) : sqfreeWeight d ≤ (1 : ℝ) / (d.totient : ℝ) := by
  unfold sqfreeWeight
  split_ifs
  · exact le_rfl
  · positivity

lemma sqfreeWeight_one : sqfreeWeight 1 = 1 := by
  simp [sqfreeWeight]

lemma sqfreeWeight_mul {u v : ℕ} (huv : u.Coprime v) :
    sqfreeWeight (u * v) = sqfreeWeight u * sqfreeWeight v := by
  unfold sqfreeWeight
  by_cases hu : Squarefree u <;> by_cases hv : Squarefree v <;>
    simp [Nat.squarefree_mul huv, Nat.totient_mul huv, hu, hv, Nat.cast_mul]
  ring

lemma sum_divisors_sqfreeWeight (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, sqfreeWeight d = (n : ℝ) / (n.totient : ℝ) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [sqfreeWeight_one]
  | prime_pow p k hp hk =>
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    have hsum : ∑ i ∈ Finset.range (k + 1), sqfreeWeight (p ^ i) =
        sqfreeWeight (p ^ 0) + sqfreeWeight (p ^ 1) := by
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      · intro i hi hni
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
        have hi2 : 2 ≤ i := by omega
        have hnsq : ¬ Squarefree (p ^ i) := by
          intro hsq
          have hdvd : p * p ∣ p ^ i := by
            rw [← sq]
            exact pow_dvd_pow p hi2
          exact hp.not_isUnit (hsq p hdvd)
        simp [sqfreeWeight, hnsq]
    change ∑ i ∈ Finset.range (k + 1), sqfreeWeight (p ^ i) = _
    rw [hsum, pow_zero, pow_one, sqfreeWeight_one]
    have hsqp : Squarefree p := hp.squarefree
    rw [sqfreeWeight, ite_eq_left hsqp, Nat.totient_prime hp, Nat.totient_prime_pow hp hk]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hpk1 : (p : ℝ) ^ (k - 1) ≠ 0 := by positivity
    have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hk_eq : k - 1 + 1 = k := by omega
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
    have hp_pow : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) := by
      rw [← pow_succ, hk_eq]
    rw [hp_pow]
    field_simp
    ring
  | coprime u v hu hv huv iu iv =>
    have hbij : ∑ d ∈ (u * v).divisors, sqfreeWeight d =
        ∑ p ∈ u.divisors ×ˢ v.divisors, sqfreeWeight (p.1 * p.2) := by
      symm
      refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
      · rintro ⟨a, b⟩ hab
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        exact Nat.mem_divisors.mpr
          ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb),
           (Nat.mul_pos (by omega) (by omega)).ne'⟩
      · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        obtain ⟨ha₁, hb₁⟩ := Finset.mem_product.mp h₁
        obtain ⟨ha₂, hb₂⟩ := Finset.mem_product.mp h₂
        have ha₁' : a₁ ∣ u := Nat.dvd_of_mem_divisors ha₁
        have hb₁' : b₁ ∣ v := Nat.dvd_of_mem_divisors hb₁
        have ha₂' : a₂ ∣ u := Nat.dvd_of_mem_divisors ha₂
        have hb₂' : b₂ ∣ v := Nat.dvd_of_mem_divisors hb₂
        have h12 : a₁.Coprime b₂ := (huv.coprime_dvd_left ha₁').coprime_dvd_right hb₂'
        have h21 : a₂.Coprime b₁ := (huv.coprime_dvd_left ha₂').coprime_dvd_right hb₁'
        have ha : a₁ = a₂ := Nat.dvd_antisymm
          (h12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a₁ b₁))
          (h21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right a₂ b₂))
        have hb : b₁ = b₂ := Nat.dvd_antisymm
          (h21.symm.dvd_of_dvd_mul_left (heq ▸ dvd_mul_left b₁ a₁))
          (h12.symm.dvd_of_dvd_mul_left (heq.symm ▸ dvd_mul_left b₂ a₂))
        exact Prod.ext ha hb
      · intro d hd
        obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hd)
        exact ⟨(a, b), Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨ha, by omega⟩,
           Nat.mem_divisors.mpr ⟨hb, by omega⟩⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_product]
    have hmul : ∑ a ∈ u.divisors, ∑ b ∈ v.divisors, sqfreeWeight (a * b) =
        (∑ a ∈ u.divisors, sqfreeWeight a) * (∑ b ∈ v.divisors, sqfreeWeight b) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      have hab : a.Coprime b :=
        (huv.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hb)
      exact sqfreeWeight_mul hab
    rw [hmul, iu (by omega), iv (by omega), Nat.totient_mul huv, Nat.cast_mul, Nat.cast_mul]
    ring

private def parityTwo (n : ℕ) : ℕ := if Even n then 2 else 1

private lemma parityTwo_coprime {u v : ℕ} (huv : u.Coprime v) :
    parityTwo (u * v) = parityTwo u * parityTwo v := by
  have hnot : ¬ (Even u ∧ Even v) := by
    rintro ⟨hu, hv⟩
    have h2 := Nat.dvd_gcd (even_iff_two_dvd.mp hu) (even_iff_two_dvd.mp hv)
    rw [huv.gcd_eq_one] at h2
    omega
  by_cases hu : Even u
  · have hv : ¬ Even v := fun hv => hnot ⟨hu, hv⟩
    simp [parityTwo, hu, hv]
  · by_cases hv : Even v <;> simp [parityTwo, Nat.even_mul, hu, hv]

lemma nat_le_two_mul_totient_sq (n : ℕ) (hn : 0 < n) : n ≤ 2 * (n.totient) ^ 2 := by
  have hmain : n ≤ parityTwo n * (n.totient) ^ 2 := by
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => simp [parityTwo]
    | prime_pow p k hp hk =>
      rw [Nat.totient_prime_pow hp hk]
      by_cases hp2 : p = 2
      · subst hp2
        have hev : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 hk.ne')
        rw [parityTwo, ite_eq_left hev]
        norm_num
        rw [← pow_mul, ← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hodd : ¬ Even (p ^ k) := by
          rw [Nat.even_pow]
          rintro ⟨he, _⟩
          have := (Nat.Prime.even_iff hp).mp he
          omega
        rw [parityTwo, ite_eq_right hodd, one_mul, mul_pow, ← pow_mul]
        have hsq : p ≤ (p - 1) ^ 2 := by
          zify [hp.one_le]
          nlinarith
        have hpow : p ^ (k - 1) ≤ p ^ ((k - 1) * 2) :=
          Nat.pow_le_pow_right hp.pos (by omega)
        calc p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk]
          _ ≤ p ^ ((k - 1) * 2) * (p - 1) ^ 2 := Nat.mul_le_mul hpow hsq
    | coprime u v hu hv huv iu iv =>
      rw [parityTwo_coprime huv, Nat.totient_mul huv, mul_pow]
      calc u * v ≤ (parityTwo u * u.totient ^ 2) * (parityTwo v * v.totient ^ 2) :=
            Nat.mul_le_mul (iu (by omega)) (iv (by omega))
        _ = parityTwo u * parityTwo v * (u.totient ^ 2 * v.totient ^ 2) := by ring
  refine hmain.trans (Nat.mul_le_mul_right _ ?_)
  unfold parityTwo
  split_ifs <;> norm_num

lemma real_le_two_mul_totient_sq (n : ℕ) (hn : 0 < n) :
    (n : ℝ) ≤ 2 * (n.totient : ℝ) ^ 2 := by
  exact_mod_cast nat_le_two_mul_totient_sq n hn

lemma sqrt_div_sqrt_two_le_totient (n : ℕ) (hn : 0 < n) :
    Real.sqrt (n : ℝ) / Real.sqrt 2 ≤ (n.totient : ℝ) := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  have hsq : (Real.sqrt (n : ℝ)) ^ 2 ≤ ((n.totient : ℝ) * Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg n), mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [real_le_two_mul_totient_sq n hn]
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (by positivity)] at h1

lemma inv_mul_totient_le_telescope (d : ℕ) (hd : 2 ≤ d) :
    (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤
      2 * Real.sqrt 2 * ((1 : ℝ) / Real.sqrt ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (d : ℝ)) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdm : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  have hφ : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hs : Real.sqrt (d : ℝ) / Real.sqrt 2 ≤ (d.totient : ℝ) :=
    sqrt_div_sqrt_two_le_totient d (by omega)
  have h1 : (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤
      Real.sqrt 2 / ((d : ℝ) * Real.sqrt (d : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hs hd0.le
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg 2)
    have hr : (d : ℝ) * (Real.sqrt (d : ℝ) / Real.sqrt 2) * Real.sqrt 2 =
        (d : ℝ) * Real.sqrt (d : ℝ) := by
      have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp
    linarith
  refine h1.trans ?_
  have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd0
  have hsdm : 0 < Real.sqrt ((d - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hdm
  have hle : Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ Real.sqrt (d : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (by omega : d - 1 ≤ d))
  have hdiff : (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) *
      (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ)) = 1 := by
    have hsq1 : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd0.le
    have hsq2 : Real.sqrt ((d - 1 : ℕ) : ℝ) ^ 2 = ((d - 1 : ℕ) : ℝ) := Real.sq_sqrt hdm.le
    have hsub : (d : ℝ) - ((d - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      ring
    nlinarith
  have hstep : (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) ≤
      2 * ((1 : ℝ) / Real.sqrt ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (d : ℝ)) := by
    have hrhs : (1 : ℝ) / Real.sqrt ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (d : ℝ) =
        (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) /
          (Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ)) := by
      field_simp
    rw [hrhs, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod : Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
      have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd0.le
      nlinarith
    have hprod2 : Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
      linarith
    have h12 : 1 ≤ 2 * Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) := by
      nlinarith [sub_nonneg.mpr hle]
    nlinarith [mul_le_mul_of_nonneg_left h12 hd0.le]
  calc Real.sqrt 2 / ((d : ℝ) * Real.sqrt (d : ℝ))
      = Real.sqrt 2 * ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) := by ring
    _ ≤ Real.sqrt 2 * (2 * ((1 : ℝ) / Real.sqrt ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg 2)
    _ = _ := by ring

def c0 (N : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 N, sqfreeWeight d / (d : ℝ)

lemma c0_nonneg (N : ℕ) : 0 ≤ c0 N :=
  Finset.sum_nonneg fun d _ => div_nonneg (sqfreeWeight_nonneg d) (Nat.cast_nonneg d)

lemma sum_inv_mul_totient_le_four (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤ 4 := by
  cases N with
  | zero => simp
  | succ M =>
    have hsplit : ∑ d ∈ Finset.Icc 1 (M + 1), (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) =
        1 + ∑ d ∈ Finset.Icc 2 (M + 1), (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) := by
      have h1 : Finset.Icc 1 (M + 1) = insert 1 (Finset.Icc 2 (M + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp)]
      simp
    rw [hsplit]
    have htel : ∑ d ∈ Finset.Icc 2 (M + 1), (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤
        2 * Real.sqrt 2 * (1 - (1 : ℝ) / Real.sqrt ((M + 1 : ℕ) : ℝ)) := by
      calc ∑ d ∈ Finset.Icc 2 (M + 1), (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ))
          ≤ ∑ d ∈ Finset.Icc 2 (M + 1),
              2 * Real.sqrt 2 *
                ((1 : ℝ) / Real.sqrt ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (d : ℝ)) :=
            Finset.sum_le_sum fun d hd => inv_mul_totient_le_telescope d (Finset.mem_Icc.mp hd).1
        _ = 2 * Real.sqrt 2 * ∑ d ∈ Finset.Icc 2 (M + 1),
              ((1 : ℝ) / Real.sqrt ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (d : ℝ)) := by
            rw [← Finset.mul_sum]
        _ = 2 * Real.sqrt 2 * (1 - (1 : ℝ) / Real.sqrt ((M + 1 : ℕ) : ℝ)) := by
            congr 1
            have hbi : ∑ d ∈ Finset.Icc 2 (M + 1),
                ((1 : ℝ) / Real.sqrt ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (d : ℝ)) =
                ∑ i ∈ Finset.range M,
                  ((1 : ℝ) / Real.sqrt ((i + 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt ((i + 2 : ℕ) : ℝ)) := by
              refine Finset.sum_nbij' (fun d => d - 2) (fun i => i + 2) ?_ ?_ ?_ ?_ ?_
              · intro d hd; simp only [Finset.mem_Icc, Finset.mem_range] at hd ⊢; omega
              · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
              · intro d hd; simp only [Finset.mem_Icc] at hd; omega
              · intro i _; omega
              · intro d hd
                simp only [Finset.mem_Icc] at hd
                have h1 : d - 2 + 1 = d - 1 := by omega
                have h2 : d - 2 + 2 = d := by omega
                rw [h1, h2]
            rw [hbi]
            have hsum := Finset.sum_range_sub' (fun i : ℕ => (1 : ℝ) / Real.sqrt ((i + 1 : ℕ) : ℝ)) M
            have hcongr : ∑ i ∈ Finset.range M,
                ((1 : ℝ) / Real.sqrt ((i + 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt ((i + 2 : ℕ) : ℝ)) =
                ∑ i ∈ Finset.range M,
                  ((1 : ℝ) / Real.sqrt ((i + 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt ((i + 1 + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have h1 : i + 2 = i + 1 + 1 := by omega
              rw [h1]
            rw [hcongr]
            simpa using hsum
    have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
      have : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
      have h := Real.sqrt_le_sqrt this
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)] at h
    have hinv : 0 ≤ (1 : ℝ) / Real.sqrt ((M + 1 : ℕ) : ℝ) := by positivity
    nlinarith [Real.sqrt_nonneg 2]

lemma c0_le_four (N : ℕ) : c0 N ≤ 4 := by
  refine (Finset.sum_le_sum fun d _ => ?_).trans (sum_inv_mul_totient_le_four N)
  calc sqfreeWeight d / (d : ℝ) ≤ ((1 : ℝ) / (d.totient : ℝ)) / (d : ℝ) :=
        div_le_div_of_nonneg_right (sqfreeWeight_le_inv_totient d) (Nat.cast_nonneg d)
    _ = (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) := by ring

lemma sum_Icc_divisors_swap {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℕ → ℕ → α) :
    ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors, f d (n / d) =
      ∑ d ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 (M / d), f d m := by
  calc ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors, f d (n / d)
      = ∑ p ∈ (Finset.Icc 1 M).sigma (fun n => n.divisors), f p.2 (p.1 / p.2) :=
        (Finset.sum_sigma (Finset.Icc 1 M) (fun n => n.divisors) (fun p => f p.2 (p.1 / p.2))).symm
    _ = ∑ q ∈ (Finset.Icc 1 M).sigma (fun d => Finset.Icc 1 (M / d)), f q.1 q.2 := by
        refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 / p.2⟩) (fun q => ⟨q.1 * q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
        · rintro ⟨n, d⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
          obtain ⟨⟨hn1, hnM⟩, hdvd, hn0⟩ := hp
          have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
          have hdn : d ≤ n := Nat.le_of_dvd (by omega) hdvd
          refine ⟨⟨hd1, hdn.trans hnM⟩, ?_, Nat.div_le_div_right hnM⟩
          exact Nat.div_pos hdn hd1
        · rintro ⟨d, m⟩ hq
          simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq ⊢
          obtain ⟨⟨hd1, hdM⟩, ⟨hm1, hmM⟩⟩ := hq
          have hprod : d * m ≤ M := (Nat.le_div_iff_mul_le hd1).mp hmM |> fun h => by rwa [mul_comm] at h
          refine ⟨⟨Nat.mul_pos hd1 hm1, hprod⟩, dvd_mul_right d m, (Nat.mul_pos hd1 hm1).ne'⟩
        · rintro ⟨n, d⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
          ext
          · exact Nat.mul_div_cancel' hp.2.1
          · rfl
        · rintro ⟨d, m⟩ hq
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
          exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left m hq.1.1))
        · rintro ⟨n, d⟩ _
          rfl
    _ = ∑ d ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 (M / d), f d m :=
        Finset.sum_sigma (Finset.Icc 1 M) (fun d => Finset.Icc 1 (M / d)) (fun q => f q.1 q.2)

lemma sum_ratio_totient_eq (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (n : ℝ) / (n.totient : ℝ) =
      ∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * ((M / d : ℕ) : ℝ) := by
  calc ∑ n ∈ Finset.Icc 1 M, (n : ℝ) / (n.totient : ℝ)
      = ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors, sqfreeWeight d := by
        refine Finset.sum_congr rfl fun n hn => ?_
        exact (sum_divisors_sqfreeWeight n (Finset.mem_Icc.mp hn).1).symm
    _ = ∑ d ∈ Finset.Icc 1 M, ∑ _m ∈ Finset.Icc 1 (M / d), sqfreeWeight d :=
        sum_Icc_divisors_swap M (fun d _ => sqfreeWeight d)
    _ = _ := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]

lemma sum_ratio_totient_le (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (n : ℝ) / (n.totient : ℝ) ≤ 4 * (M : ℝ) := by
  rw [sum_ratio_totient_eq]
  calc ∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * ((M / d : ℕ) : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * ((M : ℝ) / (d : ℝ)) :=
        Finset.sum_le_sum fun d _ =>
          mul_le_mul_of_nonneg_left Nat.cast_div_le (sqfreeWeight_nonneg d)
    _ = (M : ℝ) * c0 M := by
        rw [c0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
    _ ≤ (M : ℝ) * 4 := mul_le_mul_of_nonneg_left (c0_le_four M) (Nat.cast_nonneg M)
    _ = 4 * (M : ℝ) := by ring

lemma sum_inv_totient_eq_harmonic (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n.totient : ℝ) =
      ∑ d ∈ Finset.Icc 1 M, (sqfreeWeight d / (d : ℝ)) * (harmonic (M / d) : ℝ) := by
  have hstep : ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n.totient : ℝ) =
      ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors, (sqfreeWeight d / (d : ℝ)) * ((1 : ℝ) / ((n / d : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hmul : ∑ d ∈ n.divisors, (sqfreeWeight d / (d : ℝ)) * ((1 : ℝ) / ((n / d : ℕ) : ℝ)) =
        (1 / (n : ℝ)) * ∑ d ∈ n.divisors, sqfreeWeight d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hcast : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      have hdpos : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos hdvd (Finset.mem_Icc.mp hn).1).ne'
      have hqpos : ((n / d : ℕ) : ℝ) ≠ 0 := by
        intro h
        rw [h, mul_zero] at hcast
        linarith
      rw [← hcast]
      field_simp
    rw [hmul, sum_divisors_sqfreeWeight n (Finset.mem_Icc.mp hn).1]
    field_simp
  rw [hstep, sum_Icc_divisors_swap M (fun d m => (sqfreeWeight d / (d : ℝ)) * ((1 : ℝ) / (m : ℝ)))]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [harmonic_eq_sum_Icc]
  push_cast
  refine Finset.sum_congr rfl fun m _ => by simp [one_div]

lemma real_harmonic_nonneg (k : ℕ) : (0 : ℝ) ≤ (harmonic k : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  exact Finset.sum_nonneg fun _ _ => by positivity

lemma real_harmonic_mono {a b : ℕ} (hab : a ≤ b) : (harmonic a : ℝ) ≤ (harmonic b : ℝ) := by
  rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc]
  push_cast
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab) (fun _ _ _ => by positivity)

lemma sum_inv_totient_le_four_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n.totient : ℝ) ≤ 4 * (1 + Real.log (M : ℝ)) := by
  rw [sum_inv_totient_eq_harmonic]
  have hlog : (0 : ℝ) ≤ 1 + Real.log (M : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast hM : (1 : ℝ) ≤ (M : ℝ))
    linarith
  calc ∑ d ∈ Finset.Icc 1 M, (sqfreeWeight d / (d : ℝ)) * (harmonic (M / d) : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 M, (sqfreeWeight d / (d : ℝ)) * (1 + Real.log (M : ℝ)) := by
        refine Finset.sum_le_sum fun d _ => ?_
        exact mul_le_mul_of_nonneg_left
          ((real_harmonic_mono (Nat.div_le_self M d)).trans (harmonic_le_one_add_log M))
          (div_nonneg (sqfreeWeight_nonneg d) (Nat.cast_nonneg d))
    _ = c0 M * (1 + Real.log (M : ℝ)) := by rw [← Finset.sum_mul, c0]
    _ ≤ 4 * (1 + Real.log (M : ℝ)) := mul_le_mul_of_nonneg_right (c0_le_four M) hlog

lemma sum_by_parts_Ioc (a b : ℕ) (f g : ℕ → ℝ) :
    ∑ d ∈ Finset.Ioc a b, (f d - f (d - 1)) * g d =
      if a < b then
        f b * g b - f a * g (a + 1) + ∑ d ∈ Finset.Ico (a + 1) b, f d * (g d - g (d + 1))
      else 0 := by
  split_ifs with hab
  · induction b with
    | zero => omega
    | succ b ih =>
      by_cases heq : a = b
      · subst heq
        have hIoc1 : Finset.Ioc a (a + 1) = {a + 1} := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
        have hIco1 : Finset.Ico (a + 1) (a + 1) = ∅ := Finset.Ico_self _
        rw [hIoc1, hIco1, Finset.sum_singleton, Finset.sum_empty]
        simp only [Nat.add_sub_cancel, add_zero]
        ring
      · have hab' : a < b := by omega
        have hIoc : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hIco : Finset.Ico (a + 1) (b + 1) = insert b (Finset.Ico (a + 1) b) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIoc, Finset.sum_insert (by simp), hIco, Finset.sum_insert (by simp), ih hab']
        simp only [Nat.add_sub_cancel]
        ring
  · have hemp : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    simp [hemp]

lemma sum_sqfreeWeight_div_tail (M N : ℕ) (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Ioc M N, sqfreeWeight d / (d : ℝ) ≤ 16 / (M : ℝ) := by
  by_cases hMN : M < N
  · let F : ℕ → ℝ := fun m => ∑ k ∈ Finset.Icc 1 m, (k : ℝ) / (k.totient : ℝ)
    let g : ℕ → ℝ := fun d => (1 : ℝ) / (d : ℝ) ^ 2
    have hF_le (m : ℕ) : F m ≤ 4 * (m : ℝ) := sum_ratio_totient_le m
    have hF_nonneg (m : ℕ) : 0 ≤ F m :=
      Finset.sum_nonneg fun k _ => by positivity
    have hdiff (d : ℕ) (hd : 1 ≤ d) : F d - F (d - 1) = (d : ℝ) / (d.totient : ℝ) := by
      have hsub : Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : d ∉ Finset.Icc 1 (d - 1) := by simp; omega
      dsimp [F]
      rw [hsub, Finset.sum_insert hnot]
      ring
    have hstep : ∑ d ∈ Finset.Ioc M N, sqfreeWeight d / (d : ℝ) ≤
        ∑ d ∈ Finset.Ioc M N, (F d - F (d - 1)) * g d := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
      rw [hdiff d hd1]
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      calc sqfreeWeight d / (d : ℝ)
          ≤ ((1 : ℝ) / (d.totient : ℝ)) / (d : ℝ) :=
            div_le_div_of_nonneg_right (sqfreeWeight_le_inv_totient d) (Nat.cast_nonneg d)
        _ = ((d : ℝ) / (d.totient : ℝ)) * ((1 : ℝ) / (d : ℝ) ^ 2) := by field_simp
    refine hstep.trans ?_
    rw [sum_by_parts_Ioc M N F g, ite_eq_left hMN]
    have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hbd1 : F N * g N ≤ 4 / (M : ℝ) := by
      calc F N * g N ≤ (4 * (N : ℝ)) * ((1 : ℝ) / (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (hF_le N) (by positivity)
        _ = 4 / (N : ℝ) := by field_simp
        _ ≤ 4 / (M : ℝ) := div_le_div_of_nonneg_left (by norm_num) hM0 (by exact_mod_cast hMN.le)
    have hbd2 : 0 ≤ F M * g (M + 1) := mul_nonneg (hF_nonneg M) (by positivity)
    have hmid : ∑ d ∈ Finset.Ico (M + 1) N, F d * (g d - g (d + 1)) ≤ 12 / (M : ℝ) := by
      have hterm (d : ℕ) (hd : d ∈ Finset.Ico (M + 1) N) :
          F d * (g d - g (d + 1)) ≤ 12 * ((1 : ℝ) / (d : ℝ) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ico.mp hd).1; omega
        have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hgdiff : 0 ≤ g d - g (d + 1) := by
          dsimp [g]
          rw [sub_nonneg]
          apply one_div_le_one_div_of_le (by positivity)
          push_cast
          nlinarith
        calc F d * (g d - g (d + 1))
            ≤ (4 * (d : ℝ)) * (g d - g (d + 1)) := mul_le_mul_of_nonneg_right (hF_le d) hgdiff
          _ ≤ 12 * ((1 : ℝ) / (d : ℝ) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
              dsimp [g]
              push_cast
              have hdn : (d : ℝ) + 1 > 0 := by linarith
              rw [show (1 : ℝ) / (d : ℝ) ^ 2 - 1 / ((d : ℝ) + 1) ^ 2 =
                  (2 * (d : ℝ) + 1) / ((d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) by field_simp; ring]
              rw [show (1 : ℝ) / (d : ℝ) - 1 / ((d : ℝ) + 1) =
                  1 / ((d : ℝ) * ((d : ℝ) + 1)) by field_simp; ring]
              rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith only [hd0]
      calc ∑ d ∈ Finset.Ico (M + 1) N, F d * (g d - g (d + 1))
          ≤ ∑ d ∈ Finset.Ico (M + 1) N, 12 * ((1 : ℝ) / (d : ℝ) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = 12 * ∑ d ∈ Finset.Ico (M + 1) N, ((1 : ℝ) / (d : ℝ) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum]
        _ = 12 * ((1 : ℝ) / ((M + 1 : ℕ) : ℝ) - (1 : ℝ) / (N : ℝ)) := by
            congr 1
            have hbi : ∑ d ∈ Finset.Ico (M + 1) N,
                ((1 : ℝ) / (d : ℝ) - (1 : ℝ) / ((d + 1 : ℕ) : ℝ)) =
                ∑ i ∈ Finset.range (N - (M + 1)),
                  ((1 : ℝ) / ((M + 1 + i : ℕ) : ℝ) - (1 : ℝ) / ((M + 1 + i + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_nbij' (fun d => d - (M + 1)) (fun i => M + 1 + i) ?_ ?_ ?_ ?_ ?_
              · intro d hd; simp only [Finset.mem_Ico, Finset.mem_range] at hd ⊢; omega
              · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
              · intro d hd; simp only [Finset.mem_Ico] at hd; omega
              · intro i _; omega
              · intro d hd
                simp only [Finset.mem_Ico] at hd
                have heq : M + 1 + (d - (M + 1)) = d := by omega
                rw [heq]
            rw [hbi]
            have hsum := Finset.sum_range_sub'
              (fun i : ℕ => (1 : ℝ) / ((M + 1 + i : ℕ) : ℝ)) (N - (M + 1))
            have hlen : M + 1 + (N - (M + 1)) = N := by omega
            simpa [hlen, Nat.add_assoc] using hsum
        _ ≤ 12 * ((1 : ℝ) / (M : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            have h1 : (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / (M : ℝ) :=
              one_div_le_one_div_of_le hM0 (by exact_mod_cast Nat.le_succ M)
            have h2 : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by positivity
            linarith
        _ = 12 / (M : ℝ) := by ring
    have hsum16 : (4 : ℝ) / (M : ℝ) + 12 / (M : ℝ) = 16 / (M : ℝ) := by ring
    linarith
  · have hemp : Finset.Ioc M N = ∅ := Finset.Ioc_eq_empty hMN
    rw [hemp, Finset.sum_empty]
    positivity

lemma log_add_two_le_two_sqrt {t : ℝ} (ht : 0 < t) :
    Real.log t + 2 ≤ 2 * Real.sqrt t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    rw [Real.log_sqrt ht.le]
    ring
  linarith

lemma sum_sqfreeWeight_div_log_tail (a b : ℕ) (ha : 1 ≤ a) :
    ∑ d ∈ Finset.Ioc a b, (sqfreeWeight d / (d : ℝ)) * (Real.log ((d : ℝ) / (a : ℝ)) + 2) ≤
      56 / (a : ℝ) := by
  by_cases hab : a < b
  · have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    let F : ℕ → ℝ := fun m => ∑ k ∈ Finset.Icc 1 m, (k : ℝ) / (k.totient : ℝ)
    let g : ℕ → ℝ := fun d => (Real.log ((d : ℝ) / (a : ℝ)) + 2) / (d : ℝ) ^ 2
    have hF_le (m : ℕ) : F m ≤ 4 * (m : ℝ) := sum_ratio_totient_le m
    have hF_nonneg (m : ℕ) : 0 ≤ F m := Finset.sum_nonneg fun k _ => by positivity
    have hdiff (d : ℕ) (hd : 1 ≤ d) : F d - F (d - 1) = (d : ℝ) / (d.totient : ℝ) := by
      have hsub : Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : d ∉ Finset.Icc 1 (d - 1) := by simp; omega
      dsimp [F]
      rw [hsub, Finset.sum_insert hnot]
      ring
    have hstep : ∑ d ∈ Finset.Ioc a b,
        (sqfreeWeight d / (d : ℝ)) * (Real.log ((d : ℝ) / (a : ℝ)) + 2) ≤
        ∑ d ∈ Finset.Ioc a b, (F d - F (d - 1)) * g d := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hda : a < d := (Finset.mem_Ioc.mp hd).1
      have hd1 : 1 ≤ d := by omega
      have hlogpos : 0 ≤ Real.log ((d : ℝ) / (a : ℝ)) + 2 := by
        have h1 : (1 : ℝ) ≤ (d : ℝ) / (a : ℝ) := (one_le_div ha0).mpr (by exact_mod_cast hda.le)
        linarith [Real.log_nonneg h1]
      rw [hdiff d hd1]
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      calc (sqfreeWeight d / (d : ℝ)) * (Real.log ((d : ℝ) / (a : ℝ)) + 2)
          ≤ (((1 : ℝ) / (d.totient : ℝ)) / (d : ℝ)) * (Real.log ((d : ℝ) / (a : ℝ)) + 2) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (sqfreeWeight_le_inv_totient d) (Nat.cast_nonneg d))
              hlogpos
        _ = ((d : ℝ) / (d.totient : ℝ)) * ((Real.log ((d : ℝ) / (a : ℝ)) + 2) / (d : ℝ) ^ 2) := by
            field_simp
    refine hstep.trans ?_
    rw [sum_by_parts_Ioc a b F g, ite_eq_left hab]
    have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hbd1 : F b * g b ≤ 8 / (a : ℝ) := by
      have hlb : Real.log ((b : ℝ) / (a : ℝ)) + 2 ≤ 2 * Real.sqrt ((b : ℝ) / (a : ℝ)) :=
        log_add_two_le_two_sqrt (div_pos hb0 ha0)
      have hgb_nonneg : 0 ≤ g b := by
        dsimp [g]
        have h1 : (1 : ℝ) ≤ (b : ℝ) / (a : ℝ) := (one_le_div ha0).mpr (by exact_mod_cast hab.le)
        have := Real.log_nonneg h1
        positivity
      calc F b * g b ≤ (4 * (b : ℝ)) * ((2 * Real.sqrt ((b : ℝ) / (a : ℝ))) / (b : ℝ) ^ 2) := by
            refine mul_le_mul (hF_le b) (div_le_div_of_nonneg_right hlb (by positivity)) hgb_nonneg (by positivity)
        _ = 8 * (Real.sqrt (b : ℝ) / Real.sqrt (a : ℝ)) / (b : ℝ) := by
            rw [Real.sqrt_div hb0.le]
            field_simp
            ring
        _ = 8 / (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) := by
            have hsqb : Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) = (b : ℝ) := Real.mul_self_sqrt hb0.le
            rw [← mul_div_assoc, div_div, div_eq_div_iff (by positivity) (by positivity)]
            calc 8 * Real.sqrt (b : ℝ) * (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ))
                = 8 * Real.sqrt (a : ℝ) * (Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ)) := by ring
              _ = 8 * (Real.sqrt (a : ℝ) * (b : ℝ)) := by rw [hsqb]; ring
        _ ≤ 8 / (a : ℝ) := by
            apply div_le_div_of_nonneg_left (by norm_num) ha0
            have hle : Real.sqrt (a : ℝ) ≤ Real.sqrt (b : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast hab.le)
            have hsqa : Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) = (a : ℝ) := Real.mul_self_sqrt ha0.le
            nlinarith only [hle, hsqa, Real.sqrt_nonneg (a : ℝ)]
    have hbd2 : 0 ≤ F a * g (a + 1) := by
      apply mul_nonneg (hF_nonneg a)
      dsimp [g]
      have h1 : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) / (a : ℝ) :=
        (one_le_div ha0).mpr (by exact_mod_cast Nat.le_succ a)
      have := Real.log_nonneg h1
      positivity
    have hmid : ∑ d ∈ Finset.Ico (a + 1) b, F d * (g d - g (d + 1)) ≤ 48 / (a : ℝ) := by
      have hterm (d : ℕ) (hd : d ∈ Finset.Ico (a + 1) b) :
          F d * (g d - g (d + 1)) ≤
            (48 / Real.sqrt (a : ℝ)) *
              ((1 : ℝ) / Real.sqrt (d : ℝ) - (1 : ℝ) / Real.sqrt ((d + 1 : ℕ) : ℝ)) := by
        have hda : a + 1 ≤ d := (Finset.mem_Ico.mp hd).1
        have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hdp0 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d + 1)
        have hlogmono : Real.log ((d : ℝ) / (a : ℝ)) ≤ Real.log (((d + 1 : ℕ) : ℝ) / (a : ℝ)) :=
          Real.log_le_log (div_pos hd0 ha0)
            (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ d) ha0.le)
        have hlogpos : 0 ≤ Real.log ((d : ℝ) / (a : ℝ)) + 2 := by
          have h1 : (1 : ℝ) ≤ (d : ℝ) / (a : ℝ) := (one_le_div ha0).mpr (by exact_mod_cast (by omega : a ≤ d))
          linarith [Real.log_nonneg h1]
        have hg_le : g d - g (d + 1) ≤
            (Real.log ((d : ℝ) / (a : ℝ)) + 2) *
              ((1 : ℝ) / (d : ℝ) ^ 2 - (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2) := by
          dsimp [g]
          have hsub : (Real.log ((d : ℝ) / (a : ℝ)) + 2) / ((d + 1 : ℕ) : ℝ) ^ 2 ≤
              (Real.log (((d + 1 : ℕ) : ℝ) / (a : ℝ)) + 2) / ((d + 1 : ℕ) : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg ((d + 1 : ℕ) : ℝ))
          linarith [show (Real.log ((d : ℝ) / (a : ℝ)) + 2) *
              ((1 : ℝ) / (d : ℝ) ^ 2 - (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2) =
              (Real.log ((d : ℝ) / (a : ℝ)) + 2) / (d : ℝ) ^ 2 -
              (Real.log ((d : ℝ) / (a : ℝ)) + 2) / ((d + 1 : ℕ) : ℝ) ^ 2 by ring]
        have hinv_diff : (1 : ℝ) / (d : ℝ) ^ 2 - (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2 ≤
            3 / ((d : ℝ) ^ 2 * ((d + 1 : ℕ) : ℝ)) := by
          push_cast
          rw [show (1 : ℝ) / (d : ℝ) ^ 2 - 1 / ((d : ℝ) + 1) ^ 2 =
              (2 * (d : ℝ) + 1) / ((d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) by field_simp; ring]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hd0]
        have hinv_nonneg : 0 ≤ (1 : ℝ) / (d : ℝ) ^ 2 - (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2 := by
          rw [sub_nonneg]
          apply one_div_le_one_div_of_le (by positivity)
          exact pow_le_pow_left₀ hd0.le (by exact_mod_cast Nat.le_succ d) 2
        have hg_step : g d - g (d + 1) ≤
            (6 * Real.sqrt (d : ℝ) / Real.sqrt (a : ℝ)) / ((d : ℝ) ^ 2 * ((d + 1 : ℕ) : ℝ)) := by
          have hlb : Real.log ((d : ℝ) / (a : ℝ)) + 2 ≤ 2 * Real.sqrt ((d : ℝ) / (a : ℝ)) :=
            log_add_two_le_two_sqrt (div_pos hd0 ha0)
          rw [Real.sqrt_div hd0.le] at hlb
          calc g d - g (d + 1)
              ≤ (2 * (Real.sqrt (d : ℝ) / Real.sqrt (a : ℝ))) *
                  (3 / ((d : ℝ) ^ 2 * ((d + 1 : ℕ) : ℝ))) :=
                hg_le.trans (mul_le_mul hlb hinv_diff hinv_nonneg (by positivity))
            _ = _ := by ring
        have hprod : F d * (g d - g (d + 1)) ≤
            (24 / Real.sqrt (a : ℝ)) * (1 / (Real.sqrt (d : ℝ) * ((d + 1 : ℕ) : ℝ))) := by
          by_cases hg0 : 0 ≤ g d - g (d + 1)
          · calc F d * (g d - g (d + 1))
                ≤ (4 * (d : ℝ)) *
                    ((6 * Real.sqrt (d : ℝ) / Real.sqrt (a : ℝ)) /
                      ((d : ℝ) ^ 2 * ((d + 1 : ℕ) : ℝ))) :=
                  mul_le_mul (hF_le d) hg_step hg0 (by positivity)
              _ = (24 / Real.sqrt (a : ℝ)) * (1 / (Real.sqrt (d : ℝ) * ((d + 1 : ℕ) : ℝ))) := by
                  have hsd : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd0).ne'
                  have hsqd : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd0.le
                  rw [show (d : ℝ) ^ 2 = (d : ℝ) * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) by rw [hsqd, sq]]
                  field_simp
                  ring
          · have hle0 : F d * (g d - g (d + 1)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (hF_nonneg d) (le_of_not_ge hg0)
            exact hle0.trans (by positivity)
        refine hprod.trans ?_
        have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd0
        have hsdp : 0 < Real.sqrt ((d + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hdp0
        have hle_sd : Real.sqrt (d : ℝ) ≤ Real.sqrt ((d + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ d)
        have hdiff_sq : (Real.sqrt ((d + 1 : ℕ) : ℝ) - Real.sqrt (d : ℝ)) *
            (Real.sqrt ((d + 1 : ℕ) : ℝ) + Real.sqrt (d : ℝ)) = 1 := by
          have h1 : Real.sqrt ((d + 1 : ℕ) : ℝ) ^ 2 = ((d + 1 : ℕ) : ℝ) := Real.sq_sqrt hdp0.le
          have h2 : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd0.le
          have h3 : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
          nlinarith only [h1, h2, h3]
        have htel_step : (1 : ℝ) / (Real.sqrt (d : ℝ) * ((d + 1 : ℕ) : ℝ)) ≤
            2 * ((1 : ℝ) / Real.sqrt (d : ℝ) - (1 : ℝ) / Real.sqrt ((d + 1 : ℕ) : ℝ)) := by
          rw [show (1 : ℝ) / Real.sqrt (d : ℝ) - (1 : ℝ) / Real.sqrt ((d + 1 : ℕ) : ℝ) =
              (Real.sqrt ((d + 1 : ℕ) : ℝ) - Real.sqrt (d : ℝ)) /
                (Real.sqrt (d : ℝ) * Real.sqrt ((d + 1 : ℕ) : ℝ)) by field_simp]
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          have hsqp : Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.sqrt ((d + 1 : ℕ) : ℝ) =
              ((d + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hdp0.le
          have hsum_le : Real.sqrt ((d + 1 : ℕ) : ℝ) + Real.sqrt (d : ℝ) ≤
              2 * Real.sqrt ((d + 1 : ℕ) : ℝ) := by linarith
          have hkey : 1 ≤ 2 * Real.sqrt ((d + 1 : ℕ) : ℝ) *
              (Real.sqrt ((d + 1 : ℕ) : ℝ) - Real.sqrt (d : ℝ)) := by
            nlinarith only [hdiff_sq, hsum_le, sub_nonneg.mpr hle_sd]
          calc 1 * (Real.sqrt (d : ℝ) * Real.sqrt ((d + 1 : ℕ) : ℝ))
              = Real.sqrt (d : ℝ) * Real.sqrt ((d + 1 : ℕ) : ℝ) * 1 := by ring
            _ ≤ Real.sqrt (d : ℝ) * Real.sqrt ((d + 1 : ℕ) : ℝ) *
                  (2 * Real.sqrt ((d + 1 : ℕ) : ℝ) *
                    (Real.sqrt ((d + 1 : ℕ) : ℝ) - Real.sqrt (d : ℝ))) :=
                mul_le_mul_of_nonneg_left hkey (by positivity)
            _ = 2 * (Real.sqrt ((d + 1 : ℕ) : ℝ) - Real.sqrt (d : ℝ)) *
                  (Real.sqrt (d : ℝ) * (Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.sqrt ((d + 1 : ℕ) : ℝ))) := by
                ring
            _ = 2 * (Real.sqrt ((d + 1 : ℕ) : ℝ) - Real.sqrt (d : ℝ)) *
                  (Real.sqrt (d : ℝ) * ((d + 1 : ℕ) : ℝ)) := by rw [hsqp]
        calc (24 / Real.sqrt (a : ℝ)) * (1 / (Real.sqrt (d : ℝ) * ((d + 1 : ℕ) : ℝ)))
            ≤ (24 / Real.sqrt (a : ℝ)) *
                (2 * ((1 : ℝ) / Real.sqrt (d : ℝ) - (1 : ℝ) / Real.sqrt ((d + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left htel_step (by positivity)
          _ = _ := by ring
      calc ∑ d ∈ Finset.Ico (a + 1) b, F d * (g d - g (d + 1))
          ≤ ∑ d ∈ Finset.Ico (a + 1) b,
              (48 / Real.sqrt (a : ℝ)) *
                ((1 : ℝ) / Real.sqrt (d : ℝ) - (1 : ℝ) / Real.sqrt ((d + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (48 / Real.sqrt (a : ℝ)) * ∑ d ∈ Finset.Ico (a + 1) b,
              ((1 : ℝ) / Real.sqrt (d : ℝ) - (1 : ℝ) / Real.sqrt ((d + 1 : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum]
        _ = (48 / Real.sqrt (a : ℝ)) *
              ((1 : ℝ) / Real.sqrt ((a + 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (b : ℝ)) := by
            congr 1
            have hbi : ∑ d ∈ Finset.Ico (a + 1) b,
                ((1 : ℝ) / Real.sqrt (d : ℝ) - (1 : ℝ) / Real.sqrt ((d + 1 : ℕ) : ℝ)) =
                ∑ i ∈ Finset.range (b - (a + 1)),
                  ((1 : ℝ) / Real.sqrt ((a + 1 + i : ℕ) : ℝ) -
                    (1 : ℝ) / Real.sqrt ((a + 1 + i + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_nbij' (fun d => d - (a + 1)) (fun i => a + 1 + i) ?_ ?_ ?_ ?_ ?_
              · intro d hd; simp only [Finset.mem_Ico, Finset.mem_range] at hd ⊢; omega
              · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
              · intro d hd; simp only [Finset.mem_Ico] at hd; omega
              · intro i _; omega
              · intro d hd
                simp only [Finset.mem_Ico] at hd
                have heq : a + 1 + (d - (a + 1)) = d := by omega
                rw [heq]
            rw [hbi]
            have hsum := Finset.sum_range_sub'
              (fun i : ℕ => (1 : ℝ) / Real.sqrt ((a + 1 + i : ℕ) : ℝ)) (b - (a + 1))
            have hlen : a + 1 + (b - (a + 1)) = b := by omega
            simpa [hlen, Nat.add_assoc] using hsum
        _ ≤ (48 / Real.sqrt (a : ℝ)) * ((1 : ℝ) / Real.sqrt (a : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have h1 : (1 : ℝ) / Real.sqrt ((a + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / Real.sqrt (a : ℝ) :=
              one_div_le_one_div_of_le (Real.sqrt_pos.mpr ha0)
                (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ a))
            have h2 : (0 : ℝ) ≤ (1 : ℝ) / Real.sqrt (b : ℝ) := by positivity
            linarith
        _ = 48 / (a : ℝ) := by
            rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt ha0.le]
    have hsum56 : (8 : ℝ) / (a : ℝ) + 48 / (a : ℝ) = 56 / (a : ℝ) := by ring
    linarith
  · have hemp : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty hab
    rw [hemp, Finset.sum_empty]
    positivity

lemma sum_ratio_totient_asymp (u N : ℕ) (hu : 1 ≤ u) (huN : u ≤ N) :
    |∑ k ∈ Finset.Icc 1 u, (k : ℝ) / (k.totient : ℝ) - c0 N * (u : ℝ)| ≤
      20 * (1 + Real.log (u : ℝ)) := by
  have hu0 : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hlog : (0 : ℝ) ≤ Real.log (u : ℝ) := Real.log_nonneg (by exact_mod_cast hu)
  have hsplit : c0 N = c0 u + ∑ d ∈ Finset.Ioc u N, sqfreeWeight d / (d : ℝ) := by
    unfold c0
    have hdisj : Disjoint (Finset.Icc 1 u) (Finset.Ioc u N) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      have := (Finset.mem_Icc.mp hd1).2
      have := (Finset.mem_Ioc.mp hd2).1
      omega
    have hunion : Finset.Icc 1 u ∪ Finset.Ioc u N = Finset.Icc 1 N := by
      ext d; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [← Finset.sum_union hdisj, hunion]
  rw [sum_ratio_totient_eq, hsplit, add_mul]
  have h1 : |∑ d ∈ Finset.Icc 1 u, sqfreeWeight d * ((u / d : ℕ) : ℝ) - c0 u * (u : ℝ)| ≤
      4 * (1 + Real.log (u : ℝ)) := by
    have hrew : c0 u * (u : ℝ) = ∑ d ∈ Finset.Icc 1 u, sqfreeWeight d * ((u : ℝ) / (d : ℝ)) := by
      rw [c0, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hrew, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Finset.Icc 1 u,
          |sqfreeWeight d * ((u / d : ℕ) : ℝ) - sqfreeWeight d * ((u : ℝ) / (d : ℝ))|
        ≤ ∑ d ∈ Finset.Icc 1 u, (1 : ℝ) / (d.totient : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (sqfreeWeight_nonneg d)]
          have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
          have hle1 : ((u / d : ℕ) : ℝ) ≤ (u : ℝ) / (d : ℝ) := Nat.cast_div_le
          have hge1 : (u : ℝ) / (d : ℝ) - 1 ≤ ((u / d : ℕ) : ℝ) := by
            have hdiv := Nat.div_add_mod u d
            have hmod : u % d < d := Nat.mod_lt u (Finset.mem_Icc.mp hd).1
            have hcast : (d : ℝ) * ((u / d : ℕ) : ℝ) + ((u % d : ℕ) : ℝ) = (u : ℝ) := by
              exact_mod_cast hdiv
            have hmod' : ((u % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hmod
            rw [sub_le_iff_le_add, div_le_iff₀ hd0]
            linarith only [hcast, hmod']
          have habs : |((u / d : ℕ) : ℝ) - (u : ℝ) / (d : ℝ)| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith
          calc sqfreeWeight d * |((u / d : ℕ) : ℝ) - (u : ℝ) / (d : ℝ)|
              ≤ sqfreeWeight d * 1 := mul_le_mul_of_nonneg_left habs (sqfreeWeight_nonneg d)
            _ = sqfreeWeight d := mul_one _
            _ ≤ (1 : ℝ) / (d.totient : ℝ) := sqfreeWeight_le_inv_totient d
      _ ≤ 4 * (1 + Real.log (u : ℝ)) := sum_inv_totient_le_four_log u hu
  have h2 : |(∑ d ∈ Finset.Ioc u N, sqfreeWeight d / (d : ℝ)) * (u : ℝ)| ≤ 16 := by
    rw [abs_of_nonneg (mul_nonneg (Finset.sum_nonneg fun d _ =>
      div_nonneg (sqfreeWeight_nonneg d) (Nat.cast_nonneg d)) hu0.le)]
    calc (∑ d ∈ Finset.Ioc u N, sqfreeWeight d / (d : ℝ)) * (u : ℝ)
        ≤ (16 / (u : ℝ)) * (u : ℝ) :=
          mul_le_mul_of_nonneg_right (sum_sqfreeWeight_div_tail u N hu) hu0.le
      _ = 16 := by field_simp
  have htri := abs_sub_le
    (∑ d ∈ Finset.Icc 1 u, sqfreeWeight d * ((u / d : ℕ) : ℝ))
    (c0 u * (u : ℝ))
    (c0 u * (u : ℝ) + (∑ d ∈ Finset.Ioc u N, sqfreeWeight d / (d : ℝ)) * (u : ℝ))
  have hsub2 : c0 u * (u : ℝ) -
      (c0 u * (u : ℝ) + (∑ d ∈ Finset.Ioc u N, sqfreeWeight d / (d : ℝ)) * (u : ℝ)) =
      -((∑ d ∈ Finset.Ioc u N, sqfreeWeight d / (d : ℝ)) * (u : ℝ)) := by ring
  rw [hsub2, abs_neg] at htri
  linarith

lemma sum_Icc_nat_real (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (k : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih]
    push_cast
    ring

lemma sum_sq_div_totient_asymp (u N : ℕ) (hu : 1 ≤ u) (huN : u ≤ N) :
    |∑ k ∈ Finset.Icc 1 u, (k : ℝ) ^ 2 / (k.totient : ℝ) - (1 / 2) * c0 N * (u : ℝ) ^ 2| ≤
      16 * (u : ℝ) * (1 + Real.log (u : ℝ)) := by
  have hu0 : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hlog : (0 : ℝ) ≤ Real.log (u : ℝ) := Real.log_nonneg (by exact_mod_cast hu)
  have heq : ∑ k ∈ Finset.Icc 1 u, (k : ℝ) ^ 2 / (k.totient : ℝ) =
      ∑ d ∈ Finset.Icc 1 u,
        sqfreeWeight d * (d : ℝ) * ((((u / d : ℕ) : ℝ) * (((u / d : ℕ) : ℝ) + 1)) / 2) := by
    have h1 : ∑ k ∈ Finset.Icc 1 u, (k : ℝ) ^ 2 / (k.totient : ℝ) =
        ∑ k ∈ Finset.Icc 1 u, ∑ d ∈ k.divisors, sqfreeWeight d * (d : ℝ) * ((k / d : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 0 < k := (Finset.mem_Icc.mp hk).1
      calc (k : ℝ) ^ 2 / (k.totient : ℝ)
          = (k : ℝ) * ((k : ℝ) / (k.totient : ℝ)) := by ring
        _ = (k : ℝ) * ∑ d ∈ k.divisors, sqfreeWeight d := by rw [sum_divisors_sqfreeWeight k hk1]
        _ = ∑ d ∈ k.divisors, sqfreeWeight d * (d : ℝ) * ((k / d : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d hd => ?_
            have hkd : (d : ℝ) * ((k / d : ℕ) : ℝ) = (k : ℝ) := by
              exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
            rw [mul_assoc, hkd, mul_comm]
    rw [h1, sum_Icc_divisors_swap u (fun d m => sqfreeWeight d * (d : ℝ) * (m : ℝ))]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.mul_sum, sum_Icc_nat_real]
  have hsplit : c0 N = c0 u + ∑ d ∈ Finset.Ioc u N, sqfreeWeight d / (d : ℝ) := by
    unfold c0
    have hdisj : Disjoint (Finset.Icc 1 u) (Finset.Ioc u N) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      have := (Finset.mem_Icc.mp hd1).2
      have := (Finset.mem_Ioc.mp hd2).1
      omega
    have hunion : Finset.Icc 1 u ∪ Finset.Ioc u N = Finset.Icc 1 N := by
      ext d; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [← Finset.sum_union hdisj, hunion]
  rw [heq, hsplit]
  have h1 : |∑ d ∈ Finset.Icc 1 u,
        sqfreeWeight d * (d : ℝ) * ((((u / d : ℕ) : ℝ) * (((u / d : ℕ) : ℝ) + 1)) / 2) -
        (1 / 2) * c0 u * (u : ℝ) ^ 2| ≤ 2 * (u : ℝ) * (1 + Real.log (u : ℝ)) := by
    have hrew : (1 / 2) * c0 u * (u : ℝ) ^ 2 =
        ∑ d ∈ Finset.Icc 1 u, sqfreeWeight d * (d : ℝ) * (((u : ℝ) / (d : ℝ)) ^ 2 / 2) := by
      rw [c0, mul_comm (1 / 2 : ℝ), mul_assoc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by have := (Finset.mem_Icc.mp hd).1; omega : d ≠ 0)
      field_simp
    rw [hrew, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Finset.Icc 1 u,
          |sqfreeWeight d * (d : ℝ) * ((((u / d : ℕ) : ℝ) * (((u / d : ℕ) : ℝ) + 1)) / 2) -
            sqfreeWeight d * (d : ℝ) * (((u : ℝ) / (d : ℝ)) ^ 2 / 2)|
        ≤ ∑ d ∈ Finset.Icc 1 u, ((u : ℝ) / 2) * ((1 : ℝ) / (d.totient : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [← mul_sub, abs_mul,
            abs_of_nonneg (mul_nonneg (sqfreeWeight_nonneg d) (Nat.cast_nonneg d))]
          have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
          have hle1 : ((u / d : ℕ) : ℝ) ≤ (u : ℝ) / (d : ℝ) := Nat.cast_div_le
          have hge1 : (u : ℝ) / (d : ℝ) - 1 ≤ ((u / d : ℕ) : ℝ) := by
            have hdiv := Nat.div_add_mod u d
            have hmod : u % d < d := Nat.mod_lt u (Finset.mem_Icc.mp hd).1
            have hcast : (d : ℝ) * ((u / d : ℕ) : ℝ) + ((u % d : ℕ) : ℝ) = (u : ℝ) := by
              exact_mod_cast hdiv
            have hmod' : ((u % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hmod
            rw [sub_le_iff_le_add, div_le_iff₀ hd0]
            linarith only [hcast, hmod']
          have hqnonneg : 0 ≤ ((u / d : ℕ) : ℝ) := Nat.cast_nonneg _
          have habs : |(((u / d : ℕ) : ℝ) * (((u / d : ℕ) : ℝ) + 1)) / 2 -
              ((u : ℝ) / (d : ℝ)) ^ 2 / 2| ≤ ((u : ℝ) / (d : ℝ)) / 2 := by
            rw [abs_le]
            constructor <;> nlinarith only [hle1, hge1, hqnonneg, div_nonneg hu0.le hd0.le]
          calc sqfreeWeight d * (d : ℝ) *
                |(((u / d : ℕ) : ℝ) * (((u / d : ℕ) : ℝ) + 1)) / 2 -
                  ((u : ℝ) / (d : ℝ)) ^ 2 / 2|
              ≤ sqfreeWeight d * (d : ℝ) * (((u : ℝ) / (d : ℝ)) / 2) :=
                mul_le_mul_of_nonneg_left habs (mul_nonneg (sqfreeWeight_nonneg d) hd0.le)
            _ = ((u : ℝ) / 2) * sqfreeWeight d := by field_simp
            _ ≤ ((u : ℝ) / 2) * ((1 : ℝ) / (d.totient : ℝ)) :=
                mul_le_mul_of_nonneg_left (sqfreeWeight_le_inv_totient d) (by positivity)
      _ = ((u : ℝ) / 2) * ∑ d ∈ Finset.Icc 1 u, (1 : ℝ) / (d.totient : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ ((u : ℝ) / 2) * (4 * (1 + Real.log (u : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_inv_totient_le_four_log u hu) (by positivity)
      _ = 2 * (u : ℝ) * (1 + Real.log (u : ℝ)) := by ring
  have h2 : |(1 / 2) * (∑ d ∈ Finset.Ioc u N, sqfreeWeight d / (d : ℝ)) * (u : ℝ) ^ 2| ≤
      8 * (u : ℝ) := by
    rw [abs_of_nonneg (by
      have hsn : 0 ≤ ∑ d ∈ Finset.Ioc u N, sqfreeWeight d / (d : ℝ) :=
        Finset.sum_nonneg fun d _ => div_nonneg (sqfreeWeight_nonneg d) (Nat.cast_nonneg d)
      positivity)]
    calc (1 / 2) * (∑ d ∈ Finset.Ioc u N, sqfreeWeight d / (d : ℝ)) * (u : ℝ) ^ 2
        ≤ (1 / 2) * (16 / (u : ℝ)) * (u : ℝ) ^ 2 := by
          have ht := sum_sqfreeWeight_div_tail u N hu
          nlinarith only [ht, sq_nonneg (u : ℝ)]
      _ = 8 * (u : ℝ) := by field_simp; ring
  have htri := abs_sub_le
    (∑ d ∈ Finset.Icc 1 u,
      sqfreeWeight d * (d : ℝ) * ((((u / d : ℕ) : ℝ) * (((u / d : ℕ) : ℝ) + 1)) / 2))
    ((1 / 2) * c0 u * (u : ℝ) ^ 2)
    ((1 / 2) * (c0 u + ∑ d ∈ Finset.Ioc u N, sqfreeWeight d / (d : ℝ)) * (u : ℝ) ^ 2)
  have hsub2 : (1 / 2) * c0 u * (u : ℝ) ^ 2 -
      (1 / 2) * (c0 u + ∑ d ∈ Finset.Ioc u N, sqfreeWeight d / (d : ℝ)) * (u : ℝ) ^ 2 =
      -((1 / 2) * (∑ d ∈ Finset.Ioc u N, sqfreeWeight d / (d : ℝ)) * (u : ℝ) ^ 2) := by ring
  rw [hsub2, abs_neg] at htri
  nlinarith only [htri, h1, h2, hu0, hlog]

lemma log_succ_le_harmonic (m : ℕ) : Real.log ((m + 1 : ℕ) : ℝ) ≤ (harmonic m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ]
    push_cast
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hstep : Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) hm1.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
      field_simp
      ring
    have hinv : ((m : ℝ) + 1)⁻¹ = 1 / ((m : ℝ) + 1) := by rw [one_div]
    have hm2 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
    push_cast at ih
    rw [hinv, hm2]
    linarith

lemma harmonic_sub_log_bound {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (h12 : m₁ ≤ m₂) :
    |(harmonic m₂ : ℝ) - (harmonic m₁ : ℝ) - Real.log ((m₂ : ℝ) / (m₁ : ℝ))| ≤
      1 / (m₁ : ℝ) := by
  have hm1pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm₁
  have hm2pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (hm₁.trans h12)
  have hdiff : (harmonic m₂ : ℝ) - (harmonic m₁ : ℝ) =
      ∑ k ∈ Finset.Ioc m₁ m₂, (1 : ℝ) / (k : ℝ) := by
    rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc]
    push_cast
    have hdisj : Disjoint (Finset.Icc 1 m₁) (Finset.Ioc m₁ m₂) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    have hunion : Finset.Icc 1 m₁ ∪ Finset.Ioc m₁ m₂ = Finset.Icc 1 m₂ := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun k _ => by simp [one_div]
  have hupper : ∑ k ∈ Finset.Ioc m₁ m₂, (1 : ℝ) / (k : ℝ) ≤ Real.log ((m₂ : ℝ) / (m₁ : ℝ)) := by
    calc ∑ k ∈ Finset.Ioc m₁ m₂, (1 : ℝ) / (k : ℝ)
        ≤ ∑ k ∈ Finset.Ioc m₁ m₂, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
          have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hkm : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
          have hneg : Real.log (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ≤ -((1 : ℝ) / (k : ℝ)) := by
            refine (Real.log_le_sub_one_of_pos (div_pos hkm hk0)).trans_eq ?_
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            field_simp
            ring
          rw [Real.log_div hkm.ne' hk0.ne'] at hneg
          linarith
      _ = Real.log (m₂ : ℝ) - Real.log (m₁ : ℝ) := by
          have hbi : ∑ k ∈ Finset.Ioc m₁ m₂, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) =
              ∑ i ∈ Finset.range (m₂ - m₁),
                (Real.log ((m₁ + i + 1 : ℕ) : ℝ) - Real.log ((m₁ + i : ℕ) : ℝ)) := by
            refine Finset.sum_nbij' (fun k => k - (m₁ + 1)) (fun i => m₁ + i + 1) ?_ ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_Ioc, Finset.mem_range] at hk ⊢; omega
            · intro i hi; simp only [Finset.mem_Ioc, Finset.mem_range] at hi ⊢; omega
            · intro k hk; simp only [Finset.mem_Ioc] at hk; omega
            · intro i _; omega
            · intro k hk
              simp only [Finset.mem_Ioc] at hk
              have h1 : m₁ + (k - (m₁ + 1)) + 1 = k := by omega
              have h2 : m₁ + (k - (m₁ + 1)) = k - 1 := by omega
              rw [h1, h2]
          rw [hbi]
          have hsum := Finset.sum_range_sub (fun i : ℕ => Real.log ((m₁ + i : ℕ) : ℝ)) (m₂ - m₁)
          have hlen : m₁ + (m₂ - m₁) = m₂ := by omega
          simpa [hlen, Nat.add_assoc] using hsum
      _ = Real.log ((m₂ : ℝ) / (m₁ : ℝ)) := (Real.log_div hm2pos.ne' hm1pos.ne').symm
  have hlower : Real.log (((m₂ + 1 : ℕ) : ℝ) / ((m₁ + 1 : ℕ) : ℝ)) ≤
      ∑ k ∈ Finset.Ioc m₁ m₂, (1 : ℝ) / (k : ℝ) := by
    calc Real.log (((m₂ + 1 : ℕ) : ℝ) / ((m₁ + 1 : ℕ) : ℝ))
        = Real.log ((m₂ + 1 : ℕ) : ℝ) - Real.log ((m₁ + 1 : ℕ) : ℝ) :=
          Real.log_div (by positivity) (by positivity)
      _ = ∑ k ∈ Finset.Ioc m₁ m₂, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
          symm
          have hbi : ∑ k ∈ Finset.Ioc m₁ m₂, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
              ∑ i ∈ Finset.range (m₂ - m₁),
                (Real.log ((m₁ + 1 + i + 1 : ℕ) : ℝ) - Real.log ((m₁ + 1 + i : ℕ) : ℝ)) := by
            refine Finset.sum_nbij' (fun k => k - (m₁ + 1)) (fun i => m₁ + 1 + i) ?_ ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_Ioc, Finset.mem_range] at hk ⊢; omega
            · intro i hi; simp only [Finset.mem_Ioc, Finset.mem_range] at hi ⊢; omega
            · intro k hk; simp only [Finset.mem_Ioc] at hk; omega
            · intro i _; omega
            · intro k hk
              simp only [Finset.mem_Ioc] at hk
              have h1 : m₁ + 1 + (k - (m₁ + 1)) = k := by omega
              rw [h1]
          rw [hbi]
          have hsum := Finset.sum_range_sub (fun i : ℕ => Real.log ((m₁ + 1 + i : ℕ) : ℝ)) (m₂ - m₁)
          have hlen : m₁ + 1 + (m₂ - m₁) = m₂ + 1 := by omega
          simpa [hlen, Nat.add_assoc] using hsum
      _ ≤ ∑ k ∈ Finset.Ioc m₁ m₂, (1 : ℝ) / (k : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by have := (Finset.mem_Ioc.mp hk).1; omega : 0 < k)
          rw [← Real.log_div (by positivity) hk0.ne']
          refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
          push_cast
          field_simp
          ring
  have hgap : Real.log ((m₂ : ℝ) / (m₁ : ℝ)) -
      Real.log (((m₂ + 1 : ℕ) : ℝ) / ((m₁ + 1 : ℕ) : ℝ)) ≤ 1 / (m₁ : ℝ) := by
    have hpos1 : 0 < ((m₁ + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : 0 < ((m₂ + 1 : ℕ) : ℝ) := by positivity
    rw [Real.log_div hm2pos.ne' hm1pos.ne', Real.log_div hpos2.ne' hpos1.ne']
    have h1 : Real.log ((m₁ + 1 : ℕ) : ℝ) - Real.log (m₁ : ℝ) ≤ 1 / (m₁ : ℝ) := by
      rw [← Real.log_div hpos1.ne' hm1pos.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hpos1 hm1pos)).trans_eq ?_
      push_cast; field_simp; ring
    have h2 : Real.log (m₂ : ℝ) ≤ Real.log ((m₂ + 1 : ℕ) : ℝ) :=
      Real.log_le_log hm2pos (by exact_mod_cast Nat.le_succ m₂)
    linarith
  rw [hdiff, abs_le]
  constructor <;> linarith

lemma sum_inv_totient_range_asymp (a b N : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbN : b ≤ N) :
    |∑ n ∈ Finset.Ioc a b, (1 : ℝ) / (n.totient : ℝ) - c0 N * Real.log ((b : ℝ) / (a : ℝ))| ≤
      100 * (1 + Real.log (a : ℝ)) / (a : ℝ) := by
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (ha.trans hab)
  have hloga : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha)
  have hlogba : 0 ≤ Real.log ((b : ℝ) / (a : ℝ)) :=
    Real.log_nonneg ((one_le_div ha0).mpr (by exact_mod_cast hab))
  have hrange : ∑ n ∈ Finset.Ioc a b, (1 : ℝ) / (n.totient : ℝ) =
      (∑ n ∈ Finset.Icc 1 b, (1 : ℝ) / (n.totient : ℝ)) -
        (∑ n ∈ Finset.Icc 1 a, (1 : ℝ) / (n.totient : ℝ)) := by
    have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    have hunion : Finset.Icc 1 a ∪ Finset.Ioc a b = Finset.Icc 1 b := by
      ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  have hsum_split : ∑ n ∈ Finset.Ioc a b, (1 : ℝ) / (n.totient : ℝ) =
      (∑ d ∈ Finset.Icc 1 a, (sqfreeWeight d / (d : ℝ)) *
          ((harmonic (b / d) : ℝ) - (harmonic (a / d) : ℝ))) +
      (∑ d ∈ Finset.Ioc a b, (sqfreeWeight d / (d : ℝ)) * (harmonic (b / d) : ℝ)) := by
    rw [hrange, sum_inv_totient_eq_harmonic b, sum_inv_totient_eq_harmonic a]
    have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    have hunion : Finset.Icc 1 a ∪ Finset.Ioc a b = Finset.Icc 1 b := by
      ext d; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [← hunion, Finset.sum_union hdisj]
    have hsub : (∑ d ∈ Finset.Icc 1 a, (sqfreeWeight d / (d : ℝ)) * (harmonic (b / d) : ℝ)) -
        (∑ d ∈ Finset.Icc 1 a, (sqfreeWeight d / (d : ℝ)) * (harmonic (a / d) : ℝ)) =
        ∑ d ∈ Finset.Icc 1 a, (sqfreeWeight d / (d : ℝ)) *
          ((harmonic (b / d) : ℝ) - (harmonic (a / d) : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    linarith
  have hc0_split : c0 N =
      (∑ d ∈ Finset.Icc 1 a, sqfreeWeight d / (d : ℝ)) +
      (∑ d ∈ Finset.Ioc a b, sqfreeWeight d / (d : ℝ)) +
      (∑ d ∈ Finset.Ioc b N, sqfreeWeight d / (d : ℝ)) := by
    unfold c0
    have h1 : Finset.Icc 1 a ∪ Finset.Ioc a b = Finset.Icc 1 b := by
      ext d; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have h2 : Finset.Icc 1 b ∪ Finset.Ioc b N = Finset.Icc 1 N := by
      ext d; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hd1 : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
      rw [Finset.disjoint_left]; intro d h1' h2'
      have := (Finset.mem_Icc.mp h1').2; have := (Finset.mem_Ioc.mp h2').1; omega
    have hd2 : Disjoint (Finset.Icc 1 b) (Finset.Ioc b N) := by
      rw [Finset.disjoint_left]; intro d h1' h2'
      have := (Finset.mem_Icc.mp h1').2; have := (Finset.mem_Ioc.mp h2').1; omega
    rw [← h2, Finset.sum_union hd2, ← h1, Finset.sum_union hd1]
  let E₁ := ∑ d ∈ Finset.Icc 1 a, (sqfreeWeight d / (d : ℝ)) *
      ((harmonic (b / d) : ℝ) - (harmonic (a / d) : ℝ) - Real.log ((b : ℝ) / (a : ℝ)))
  let E₂ := ∑ d ∈ Finset.Ioc a b, (sqfreeWeight d / (d : ℝ)) *
      ((harmonic (b / d) : ℝ) - Real.log ((b : ℝ) / (a : ℝ)))
  let E₃ := (∑ d ∈ Finset.Ioc b N, sqfreeWeight d / (d : ℝ)) * Real.log ((b : ℝ) / (a : ℝ))
  have hdecomp : ∑ n ∈ Finset.Ioc a b, (1 : ℝ) / (n.totient : ℝ) -
      c0 N * Real.log ((b : ℝ) / (a : ℝ)) = E₁ + E₂ - E₃ := by
    rw [hsum_split, hc0_split]
    dsimp [E₁, E₂, E₃]
    have hA : ∑ d ∈ Finset.Icc 1 a, (sqfreeWeight d / (d : ℝ)) *
        ((harmonic (b / d) : ℝ) - (harmonic (a / d) : ℝ) - Real.log ((b : ℝ) / (a : ℝ))) =
        (∑ d ∈ Finset.Icc 1 a, (sqfreeWeight d / (d : ℝ)) *
          ((harmonic (b / d) : ℝ) - (harmonic (a / d) : ℝ))) -
        (∑ d ∈ Finset.Icc 1 a, sqfreeWeight d / (d : ℝ)) * Real.log ((b : ℝ) / (a : ℝ)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    have hB : ∑ d ∈ Finset.Ioc a b, (sqfreeWeight d / (d : ℝ)) *
        ((harmonic (b / d) : ℝ) - Real.log ((b : ℝ) / (a : ℝ))) =
        (∑ d ∈ Finset.Ioc a b, (sqfreeWeight d / (d : ℝ)) * (harmonic (b / d) : ℝ)) -
        (∑ d ∈ Finset.Ioc a b, sqfreeWeight d / (d : ℝ)) * Real.log ((b : ℝ) / (a : ℝ)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hA, hB]
    ring
  have hE₁ : |E₁| ≤ 24 * (1 + Real.log (a : ℝ)) / (a : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Finset.Icc 1 a,
          |(sqfreeWeight d / (d : ℝ)) *
            ((harmonic (b / d) : ℝ) - (harmonic (a / d) : ℝ) - Real.log ((b : ℝ) / (a : ℝ)))|
        ≤ ∑ d ∈ Finset.Icc 1 a, (6 / (a : ℝ)) * ((1 : ℝ) / (d.totient : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨hd1, hda⟩ := Finset.mem_Icc.mp hd
          have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
          have hm1 : 1 ≤ a / d := Nat.div_pos hda hd1
          have hm12 : a / d ≤ b / d := Nat.div_le_div_right hab
          have hm1pos : (0 : ℝ) < ((a / d : ℕ) : ℝ) := by exact_mod_cast hm1
          have hm2pos : (0 : ℝ) < ((b / d : ℕ) : ℝ) := by exact_mod_cast (hm1.trans hm12)
          have h1 := harmonic_sub_log_bound hm1 hm12
          have hlog_err (u : ℕ) (hu : d ≤ u) :
              |Real.log ((u : ℝ) / (d : ℝ)) - Real.log ((u / d : ℕ) : ℝ)| ≤
                1 / ((u / d : ℕ) : ℝ) := by
            have hu0 : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (hd1.trans hu)
            have huq : 1 ≤ u / d := Nat.div_pos hu hd1
            have huq0 : (0 : ℝ) < ((u / d : ℕ) : ℝ) := by exact_mod_cast huq
            have hle : ((u / d : ℕ) : ℝ) ≤ (u : ℝ) / (d : ℝ) := Nat.cast_div_le
            have hge : (u : ℝ) / (d : ℝ) ≤ ((u / d : ℕ) : ℝ) + 1 := by
              have hdiv := Nat.div_add_mod u d
              have hmod : u % d < d := Nat.mod_lt u hd1
              have hcast : (d : ℝ) * ((u / d : ℕ) : ℝ) + ((u % d : ℕ) : ℝ) = (u : ℝ) := by
                exact_mod_cast hdiv
              have hmod' : ((u % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hmod
              rw [div_le_iff₀ hd0]; linarith only [hcast, hmod']
            rw [← Real.log_div (div_pos hu0 hd0).ne' huq0.ne',
              abs_of_nonneg (Real.log_nonneg ((one_le_div huq0).mpr hle))]
            refine (Real.log_le_sub_one_of_pos (div_pos (div_pos hu0 hd0) huq0)).trans ?_
            rw [sub_le_iff_le_add, div_le_iff₀ huq0]
            have : (1 / ((u / d : ℕ) : ℝ) + 1) * ((u / d : ℕ) : ℝ) = ((u / d : ℕ) : ℝ) + 1 := by
              field_simp; ring
            linarith
          have hlog_eq : Real.log ((b : ℝ) / (a : ℝ)) =
              Real.log ((b : ℝ) / (d : ℝ)) - Real.log ((a : ℝ) / (d : ℝ)) := by
            rw [← Real.log_div (by positivity) (by positivity)]
            congr 1; field_simp
          have hlog_m : Real.log (((b / d : ℕ) : ℝ) / ((a / d : ℕ) : ℝ)) =
              Real.log ((b / d : ℕ) : ℝ) - Real.log ((a / d : ℕ) : ℝ) :=
            Real.log_div hm2pos.ne' hm1pos.ne'
          have hinv_m : 1 / ((b / d : ℕ) : ℝ) ≤ 1 / ((a / d : ℕ) : ℝ) :=
            one_div_le_one_div_of_le hm1pos (by exact_mod_cast hm12)
          have hm1_bound : 1 / ((a / d : ℕ) : ℝ) ≤ 2 * (d : ℝ) / (a : ℝ) := by
            have hlt : (a : ℝ) / (d : ℝ) ≤ 2 * ((a / d : ℕ) : ℝ) := by
              have hdiv := Nat.div_add_mod a d
              have hmod : a % d < d := Nat.mod_lt a hd1
              have hcast : (d : ℝ) * ((a / d : ℕ) : ℝ) + ((a % d : ℕ) : ℝ) = (a : ℝ) := by
                exact_mod_cast hdiv
              have hmod' : ((a % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hmod
              have h1' : (1 : ℝ) ≤ ((a / d : ℕ) : ℝ) := by exact_mod_cast hm1
              rw [div_le_iff₀ hd0]; nlinarith only [hcast, hmod', h1', hd0]
            rw [div_le_div_iff₀ hm1pos ha0]
            have := (div_le_iff₀ hd0).mp hlt
            linarith
          have htot_err : |(harmonic (b / d) : ℝ) - (harmonic (a / d) : ℝ) -
              Real.log ((b : ℝ) / (a : ℝ))| ≤ 6 * (d : ℝ) / (a : ℝ) := by
            have hb_err := hlog_err b (hda.trans hab)
            have ha_err := hlog_err a hda
            have hident : (harmonic (b / d) : ℝ) - (harmonic (a / d) : ℝ) - Real.log ((b : ℝ) / (a : ℝ)) =
                ((harmonic (b / d) : ℝ) - (harmonic (a / d) : ℝ) -
                  Real.log (((b / d : ℕ) : ℝ) / ((a / d : ℕ) : ℝ))) -
                (Real.log ((b : ℝ) / (d : ℝ)) - Real.log ((b / d : ℕ) : ℝ)) +
                (Real.log ((a : ℝ) / (d : ℝ)) - Real.log ((a / d : ℕ) : ℝ)) := by
              rw [hlog_eq, hlog_m]; ring
            rw [hident]
            have htr1 := abs_add_le
              (((harmonic (b / d) : ℝ) - (harmonic (a / d) : ℝ) -
                  Real.log (((b / d : ℕ) : ℝ) / ((a / d : ℕ) : ℝ))) -
                (Real.log ((b : ℝ) / (d : ℝ)) - Real.log ((b / d : ℕ) : ℝ)))
              (Real.log ((a : ℝ) / (d : ℝ)) - Real.log ((a / d : ℕ) : ℝ))
            have htr2 := abs_sub
              ((harmonic (b / d) : ℝ) - (harmonic (a / d) : ℝ) -
                Real.log (((b / d : ℕ) : ℝ) / ((a / d : ℕ) : ℝ)))
              (Real.log ((b : ℝ) / (d : ℝ)) - Real.log ((b / d : ℕ) : ℝ))
            have h6 : 3 * (2 * (d : ℝ) / (a : ℝ)) = 6 * (d : ℝ) / (a : ℝ) := by ring
            linarith
          rw [abs_mul, abs_of_nonneg (div_nonneg (sqfreeWeight_nonneg d) hd0.le)]
          calc (sqfreeWeight d / (d : ℝ)) *
                |(harmonic (b / d) : ℝ) - (harmonic (a / d) : ℝ) - Real.log ((b : ℝ) / (a : ℝ))|
              ≤ (sqfreeWeight d / (d : ℝ)) * (6 * (d : ℝ) / (a : ℝ)) :=
                mul_le_mul_of_nonneg_left htot_err (div_nonneg (sqfreeWeight_nonneg d) hd0.le)
            _ = (6 / (a : ℝ)) * sqfreeWeight d := by field_simp
            _ ≤ (6 / (a : ℝ)) * ((1 : ℝ) / (d.totient : ℝ)) :=
                mul_le_mul_of_nonneg_left (sqfreeWeight_le_inv_totient d) (by positivity)
      _ = (6 / (a : ℝ)) * ∑ d ∈ Finset.Icc 1 a, (1 : ℝ) / (d.totient : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (6 / (a : ℝ)) * (4 * (1 + Real.log (a : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_inv_totient_le_four_log a ha) (by positivity)
      _ = 24 * (1 + Real.log (a : ℝ)) / (a : ℝ) := by ring
  have hE₂ : |E₂| ≤ 56 / (a : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun d hd => ?_).trans (sum_sqfreeWeight_div_log_tail a b ha)
    obtain ⟨had, hdb⟩ := Finset.mem_Ioc.mp hd
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hq1 : 1 ≤ b / d := Nat.div_pos hdb (by omega)
    have hq0 : (0 : ℝ) < ((b / d : ℕ) : ℝ) := by exact_mod_cast hq1
    have hup : (harmonic (b / d) : ℝ) ≤ 1 + Real.log ((b : ℝ) / (d : ℝ)) := by
      have h1 := harmonic_le_one_add_log (b / d)
      have h2 := Real.log_le_log hq0 (Nat.cast_div_le (m := b) (n := d))
      linarith
    have hlo : Real.log ((b : ℝ) / (d : ℝ)) ≤ (harmonic (b / d) : ℝ) := by
      have hge : (b : ℝ) / (d : ℝ) ≤ ((b / d + 1 : ℕ) : ℝ) := by
        have hdiv := Nat.div_add_mod b d
        have hmod : b % d < d := Nat.mod_lt b (by omega)
        have hcast : (d : ℝ) * ((b / d : ℕ) : ℝ) + ((b % d : ℕ) : ℝ) = (b : ℝ) := by
          exact_mod_cast hdiv
        have hmod' : ((b % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hmod
        push_cast
        rw [div_le_iff₀ hd0]; linarith only [hcast, hmod']
      exact (Real.log_le_log (div_pos hb0 hd0) hge).trans (log_succ_le_harmonic (b / d))
    have hlog_split : Real.log ((b : ℝ) / (a : ℝ)) =
        Real.log ((b : ℝ) / (d : ℝ)) + Real.log ((d : ℝ) / (a : ℝ)) := by
      rw [← Real.log_mul (div_pos hb0 hd0).ne' (div_pos hd0 ha0).ne']
      congr 1; field_simp
    have hlogda : 0 ≤ Real.log ((d : ℝ) / (a : ℝ)) :=
      Real.log_nonneg ((one_le_div ha0).mpr (by exact_mod_cast had.le))
    have habs : |(harmonic (b / d) : ℝ) - Real.log ((b : ℝ) / (a : ℝ))| ≤
        Real.log ((d : ℝ) / (a : ℝ)) + 2 := by
      rw [hlog_split, abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_nonneg (div_nonneg (sqfreeWeight_nonneg d) hd0.le)]
    exact mul_le_mul_of_nonneg_left habs (div_nonneg (sqfreeWeight_nonneg d) hd0.le)
  have hE₃ : |E₃| ≤ 16 / (a : ℝ) := by
    have hsn : 0 ≤ ∑ d ∈ Finset.Ioc b N, sqfreeWeight d / (d : ℝ) :=
      Finset.sum_nonneg fun d _ => div_nonneg (sqfreeWeight_nonneg d) (Nat.cast_nonneg d)
    rw [abs_of_nonneg (mul_nonneg hsn hlogba)]
    have hlogle : Real.log ((b : ℝ) / (a : ℝ)) ≤ (b : ℝ) / (a : ℝ) := by
      have := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
      linarith
    calc (∑ d ∈ Finset.Ioc b N, sqfreeWeight d / (d : ℝ)) * Real.log ((b : ℝ) / (a : ℝ))
        ≤ (16 / (b : ℝ)) * ((b : ℝ) / (a : ℝ)) :=
          mul_le_mul (sum_sqfreeWeight_div_tail b N (ha.trans hab)) hlogle hlogba (by positivity)
      _ = 16 / (a : ℝ) := by field_simp
  rw [hdecomp]
  have htri1 := abs_sub (E₁ + E₂) E₃
  have htri2 := abs_add_le E₁ E₂
  have h72 : (56 : ℝ) / (a : ℝ) + 16 / (a : ℝ) ≤ 76 * (1 + Real.log (a : ℝ)) / (a : ℝ) := by
    have : (72 : ℝ) ≤ 76 * (1 + Real.log (a : ℝ)) := by linarith
    calc (56 : ℝ) / (a : ℝ) + 16 / (a : ℝ) = 72 / (a : ℝ) := by ring
      _ ≤ 76 * (1 + Real.log (a : ℝ)) / (a : ℝ) := div_le_div_of_nonneg_right this ha0.le
  have h100 : 24 * (1 + Real.log (a : ℝ)) / (a : ℝ) + 76 * (1 + Real.log (a : ℝ)) / (a : ℝ) =
      100 * (1 + Real.log (a : ℝ)) / (a : ℝ) := by ring
  linarith

end
end Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptoticAux
