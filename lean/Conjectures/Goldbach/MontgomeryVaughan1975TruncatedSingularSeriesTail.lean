import Mathlib

section
namespace Conjectures.Goldbach.QuarticSquareSlice_aux

def W (A : Finset ℕ) (k : ℕ) (x : Fin 3 → ↥A) : ℤ := ∑ i, ((x i : ℕ) : ℤ)^k


private lemma succ_le_mul_pow {a : ℝ} (ha : 1 < a) (e : ℕ) :
    (e + 1 : ℝ) ≤ max 1 (1 / (a - 1)) * a ^ e := by
  have ht : 0 < a - 1 := by linarith
  have h1 : 1 + (e : ℝ) * (a - 1) ≤ a ^ e := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ a - 1) e
    simpa [add_sub_cancel] using this
  have hC1 : 1 ≤ max 1 (1 / (a - 1)) := le_max_left _ _
  have hCt : 1 ≤ max 1 (1 / (a - 1)) * (a - 1) :=
    (div_le_iff₀ ht).mp (le_max_right _ _)
  have he : (e : ℝ) ≤ max 1 (1 / (a - 1)) * (a - 1) * (e : ℝ) := by
    have := mul_le_mul_of_nonneg_right hCt (Nat.cast_nonneg e)
    linarith
  calc (e + 1 : ℝ) ≤ max 1 (1 / (a - 1)) + max 1 (1 / (a - 1)) * (a - 1) * (e : ℝ) := by
        linarith
    _ = max 1 (1 / (a - 1)) * (1 + (e : ℝ) * (a - 1)) := by ring
    _ ≤ max 1 (1 / (a - 1)) * a ^ e :=
        mul_le_mul_of_nonneg_left h1 (le_trans zero_le_one hC1)


private lemma succ_le_two_pow (e : ℕ) : (e + 1 : ℝ) ≤ (2 : ℝ) ^ e := by
  calc (e + 1 : ℝ) = 1 + (e : ℝ) * 1 := by ring
    _ ≤ (1 + 1 : ℝ) ^ e := one_add_mul_le_pow (by norm_num) e
    _ = (2 : ℝ) ^ e := by norm_num

theorem divisor_bound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ)^ε := by
  intro ε hε
  classical
  have ha : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hC0ex : ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ e : ℕ, (e + 1 : ℝ) ≤ C0 * ((2 : ℝ) ^ ε) ^ e :=
    ⟨max 1 (1 / ((2 : ℝ) ^ ε - 1)), le_max_left _ _, fun e => succ_le_mul_pow ha e⟩
  obtain ⟨C0, hC0, hC0e⟩ := hC0ex
  set P : ℕ := ⌈(2 : ℝ) ^ (ε⁻¹)⌉₊
  refine ⟨C0 ^ P, pow_pos (lt_of_lt_of_le zero_lt_one hC0) P, ?_⟩
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.divisors_zero, Real.zero_rpow hε.ne']
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.card_divisors hn
  have hper : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) ≤
        (if (p : ℝ) ^ ε < 2 then C0 else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hpa : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp2) hε.le
    by_cases h : (p : ℝ) ^ ε < 2
    · simp only [h, ↓reduceIte]
      have h1 := hC0e (n.factorization p)
      have h2 : ((2 : ℝ) ^ ε) ^ n.factorization p ≤ ((p : ℝ) ^ ε) ^ n.factorization p :=
        pow_le_pow_left₀ (le_trans zero_le_one ha.le) hpa _
      simpa using h1.trans (mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one hC0))
    · simp only [h, ↓reduceIte, one_mul]
      have h2 : (2 : ℝ) ^ n.factorization p ≤ ((p : ℝ) ^ ε) ^ n.factorization p :=
        pow_le_pow_left₀ (by norm_num) (le_of_not_gt h) _
      simpa using (succ_le_two_pow (n.factorization p)).trans h2
  have h1 : (n.divisors.card : ℝ) ≤
      ∏ p ∈ n.primeFactors,
        ((if (p : ℝ) ^ ε < 2 then C0 else 1) * ((p : ℝ) ^ ε) ^ n.factorization p) := by
    rw [hcard]
    exact Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg _) hper
  have h2 : ∏ p ∈ n.primeFactors, (if (p : ℝ) ^ ε < 2 then C0 else 1) ≤ C0 ^ P := by
    rw [← Finset.prod_filter, Finset.prod_const]
    refine pow_le_pow_right₀ hC0 ?_
    have hsub : n.primeFactors.filter (fun p : ℕ => (p : ℝ) ^ ε < 2) ⊆ Finset.range P := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_range]
      have hlt : (p : ℝ) < (2 : ℝ) ^ (ε⁻¹) :=
        (Real.lt_rpow_inv_iff_of_pos (Nat.cast_nonneg p) (by norm_num : (0 : ℝ) ≤ 2) hε).mpr hp.2
      exact Nat.lt_ceil.mpr hlt
    exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_range P))
  have h3 : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p = (n : ℝ) ^ ε := by
    have hcongr : ∀ p ∈ n.primeFactors,
        ((p : ℝ) ^ ε) ^ n.factorization p = ((p : ℝ) ^ n.factorization p) ^ ε := by
      intro p hp
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      rw [← Real.rpow_natCast ((p : ℝ) ^ ε) (n.factorization p),
        ← Real.rpow_mul hp0 ε (n.factorization p : ℝ),
        ← Real.rpow_natCast (p : ℝ) (n.factorization p),
        ← Real.rpow_mul hp0 (n.factorization p : ℝ) ε, mul_comm]
    rw [Finset.prod_congr rfl hcongr, Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    have hnprod : ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p = (n : ℝ) := by
      exact_mod_cast Nat.prod_factorization_pow_eq_self hn
    rw [hnprod]
  rw [Finset.prod_mul_distrib, h3] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right h2 ?_)
  exact Real.rpow_nonneg (Nat.cast_nonneg n) ε
end Conjectures.Goldbach.QuarticSquareSlice_aux
end

section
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


end
end Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptoticAux
end

section
open Finset ArithmeticFunction
namespace BinaryRamanujanEuler
noncomputable def u (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d ∣ N then (d:ℝ) else 0, by simp⟩
private lemma umult (N : ℕ) : (u N).IsMultiplicative := by
  constructor
  · simp [u]
  intro a b hab
  have hd : a*b ∣ N ↔ a ∣ N ∧ b ∣ N :=
    ⟨fun h => ⟨(dvd_mul_right a b).trans h,(dvd_mul_left b a).trans h⟩,
      fun h => hab.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases ha : a ∣ N <;> by_cases hb : b ∣ N <;> simp [u,hd,ha,hb]

noncomputable def c (q N : ℕ) : ℝ := ∑ d ∈ q.divisors.filter (fun d => d ∣ N),
  (d:ℝ)*(ArithmeticFunction.moebius (q/d):ℝ)
noncomputable def a (N q : ℕ) : ℝ := if Squarefree q then c q N/(q.totient:ℝ)^2 else 0
noncomputable def W (N p : ℕ) : ℝ := if p.Prime then ((if p ∣ N then (p:ℝ) else 0)-1)/((p:ℝ)-1)^2 else 0

theorem factor {q : ℕ} (N : ℕ) (hq : Squarefree q) : a N q = ∏ p ∈ q.primeFactors, W N p := by
  classical
  let μ : ArithmeticFunction ℝ := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  have hμ : μ.IsMultiplicative := isMultiplicative_moebius.intCast
  have hc : c q N = (u N*μ) q := by
    rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun d j => u N d * μ j),c,sum_filter]
    apply sum_congr rfl; intro d hd
    by_cases hh : d ∣ N <;> simp [u,μ,hh]
  have hnum := IsMultiplicative.prodPrimeFactors_add_of_squarefree (umult N) hμ hq
  rw [ArithmeticFunction.prodPrimeFactors_apply hq.ne_zero] at hnum
  have hφ : (q.totient:ℝ) = ∏ p ∈ q.primeFactors, ((p:ℝ)-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hq,
      Nat.div_self (Nat.pos_of_ne_zero hq.ne_zero),one_mul,Nat.cast_prod]
    exact prod_congr rfl (fun p hp => Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le)
  rw [a,ite_eq_left hq,hc,←hnum,hφ,←prod_pow,←prod_div_distrib]
  apply prod_congr rfl;intro p hp
  have hh := Nat.prime_of_mem_primeFactors hp
  rw [show (u N + μ) p = u N p + μ p from rfl]
  simp [W,hh,u,μ,ArithmeticFunction.moebius_apply_prime hh,sub_eq_add_neg]

theorem normW {N : ℕ} (hN : 0 < N) : Summable (fun p => ‖W N p‖) := by
  have hs := hasSum_zeta_two.summable.mul_left (4*((N:ℝ)+1))
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro p
  change ‖W N p‖ ≤ 4*((N:ℝ)+1)*(1/(p:ℝ)^2)
  by_cases hp : p.Prime
  · have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have ht : 0 < (p:ℝ)-1 := by linarith
    have hn : |(if p ∣ N then (p:ℝ) else 0)-1| ≤ (N:ℝ)+1 := by
      split_ifs with h
      · rw [abs_of_nonneg ht.le];have he : (p:ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd hN h
        linarith
      · simp
    rw [W,ite_eq_left hp,Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg ((p:ℝ)-1))]
    calc
      _ ≤ ((N:ℝ)+1)/((p:ℝ)-1)^2 := div_le_div_of_nonneg_right hn (sq_nonneg _)
      _ ≤ _ := by
        have h : (p:ℝ)^2 ≤ 4*((p:ℝ)-1)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr h2) (show 0≤3*(p:ℝ)-2 by linarith)]
        rw [mul_one_div,div_le_div_iff₀ (sq_pos_of_pos ht) (sq_pos_of_pos (by linarith))]
        nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (N:ℝ)+1 by positivity)]
  · simp [W,hp]; positivity

theorem product_sum {N : ℕ} (hN : 0 < N) :
    HasSum (a N) (∏' p, (1+W N p)) := by
  classical
  have hf := summable_finsetProd_of_summable_norm (normW hN)
  rw [tprod_one_add hf]
  let G : Set ℕ := {n | Squarefree n}
  let i : G → Finset ℕ := fun n => n.val.primeFactors
  have hi : Function.Injective i := by
    intro x y h
    apply Subtype.ext
    exact (Nat.prod_primeFactors_of_squarefree x.property).symm.trans
      ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) h).trans (Nat.prod_primeFactors_of_squarefree y.property))
  have hz (s : Finset ℕ) (hs : s ∉ Set.range i) : ∏ p ∈ s, W N p = 0 := by
    by_contra hn
    have hp (p) (h : p ∈ s) : p.Prime := by
      by_contra hnp;exact hn (prod_eq_zero h (by simp [W,hnp]))
    let d := ∏ p ∈ s, p
    have hd : d.primeFactors = s := Nat.primeFactors_prod hp
    have hsq := Nat.squarefree_prod_primeFactors d
    rw [hd] at hsq
    exact hs ⟨⟨d,hsq⟩,hd⟩
  have hsum := (hi.hasSum_iff hz).mpr hf.hasSum
  apply (hasSum_subtype_iff_of_support_subset (s := G) (by
    intro n hn; by_contra hh; exact hn (by simp [a,show ¬Squarefree n from hh]))).mp
  exact hsum.congr_fun (fun n => factor N n.property)
end BinaryRamanujanEuler

open Finset Real
namespace BinaryRamanujanEuler

noncomputable def base (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
private lemma base_mult : Multipliable base := by
  let v := fun p : ℕ => if p=2 then 0 else W 1 p
  have hv : Summable v := (normW (N:=1) (by decide)).of_norm_bounded (fun p => by
    by_cases h : p=2 <;> simp [v,h])
  have he (p : ℕ) : 1+v p = base p := by
    by_cases hp : p.Prime
    · by_cases h2 : p=2
      · subst p; norm_num [v,base]
      · have h : 2<p := lt_of_le_of_ne hp.two_le (Ne.symm h2)
        have hd : ¬p ∣ 1 := fun hh => hp.ne_one (Nat.dvd_one.mp hh)
        simp [v,base,W,hp,h2,h,hp.ne_one,sub_eq_add_neg,div_eq_mul_inv]
    · by_cases h : p=2
      · subst p; exact (hp Nat.prime_two).elim
      · simp [v,base,W,hp,h]
  exact (Real.multipliable_one_add_of_summable hv).congr he

theorem normalized {N : ℕ} (hn : 2≤N) (heven : Even N) :
    (∏' p, (1+W N p)) =
      2*(∏' p, base p)*∏ p ∈ N.primeFactors.filter (fun p => 2<p), ((p:ℝ)-1)/((p:ℝ)-2) := by
  classical
  let T := N.primeFactors.filter (fun p => 2 < p)
  let S := insert 2 T
  let r := fun p : ℕ => if p=2 then (2:ℝ) else ((p:ℝ)-1)/((p:ℝ)-2)
  let corr := fun p : ℕ => if p ∈ S then r p else 1
  have hn0 : N ≠ 0 := by omega
  have heq (p : ℕ) : 1+W N p = base p*corr p := by
    by_cases h2 : p=2
    · subst p;have hd : 2 ∣ N := even_iff_two_dvd.mp heven
      norm_num [W,base,corr,r,S,hd]
    by_cases hp : p.Prime
    · have hp2 : 2<p := lt_of_le_of_ne hp.two_le (Ne.symm h2)
      have hpr : (2:ℝ)<p := by exact_mod_cast hp2
      by_cases hd : p ∣ N
      · have hm : p∈T := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hn0⟩,hp2⟩
        simp only [W,ite_eq_left hp,ite_eq_left hd,base,ite_eq_left (And.intro hp hp2),corr,
          show p∈S from mem_insert_of_mem hm,ite_true,r,ite_eq_right h2]
        field_simp [show (p:ℝ)-1≠0 by linarith,show (p:ℝ)-2≠0 by linarith];ring
      · have hm : p∉S := by simp [S,T,h2,Nat.mem_primeFactors,hd]
        simp [W,base,corr,hp,hp2,hd,hm,sub_eq_add_neg,div_eq_mul_inv]
    · have hm : p∉S := by simp [S,T,h2,Nat.mem_primeFactors,hp]
      simp [W,base,corr,hp,hm]
  have hc : HasProd corr (∏ p ∈ S, corr p) := hasProd_prod_of_ne_finset_one (fun p hp => by simp [corr,hp])
  have hprod : (∏ p ∈ S, corr p) = 2*∏ p ∈ T, ((p:ℝ)-1)/((p:ℝ)-2) := by
    have ht : 2∉T := by simp [T]
    rw [show S=insert 2 T from rfl,prod_insert ht]
    have htwo : corr 2 = 2 := by simp [corr,S,r]
    rw [htwo];congr 1
    apply prod_congr rfl
    intro p hp
    have h2 : p≠2 := fun h => ht (h ▸ hp)
    simp [corr,show p ∈ S from mem_insert_of_mem hp,r,h2]
  calc
    _ = ∏' p, (base p*corr p) := tprod_congr heq
    _ = (∏' p,base p)*(∏ p ∈ S,corr p) := (base_mult.hasProd.mul hc).tprod_eq
    _ = _ := by rw [hprod];ring
end BinaryRamanujanEuler


theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanSeriesEulerProduct : (by
  classical
  exact
    let C₀ : ℝ := ∏' p : ℕ,
      if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun N : ℕ => 2*C₀*∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2)
    let c := fun (q N : ℕ) =>
      ∑ d ∈ q.divisors.filter (fun d => d ∣ N),
        (d : ℝ)*(ArithmeticFunction.moebius (q/d) : ℝ)
    let a := fun (q N : ℕ) =>
      if Squarefree q then c q N/(q.totient : ℝ)^2 else (0 : ℝ)
    ∀ N : ℕ, 2 ≤ N → Even N →
      Summable (fun k : ℕ => a (k+1) N) ∧ (∑' k : ℕ, a (k+1) N) = SS N) := by
  intro C₀ SS c a N hN hEven
  have hs := BinaryRamanujanEuler.product_sum (N:=N) (by omega)
  have hz : BinaryRamanujanEuler.a N 0 = 0 := by simp [BinaryRamanujanEuler.a, not_squarefree_zero]
  have htail := (summable_nat_add_iff 1).mpr hs.summable
  refine ⟨htail,?_⟩
  have he := hs.summable.tsum_eq_zero_add
  rw [hz,zero_add,hs.tsum_eq,BinaryRamanujanEuler.normalized hN hEven] at he
  exact he.symm
end

section
namespace RamanujanDivisorExpansion
noncomputable def E (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)


noncomputable def cR (q k : ℕ) : ℂ :=
  Finset.sum ((Finset.Icc 0 q).filter (fun a => Nat.Coprime a q))
    (fun a => E ((a : ℝ) * (k : ℝ) / (q : ℝ)))

lemma E_eq (x : ℝ) : E x = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) := by
  unfold E
  congr 1
  push_cast
  ring

lemma E_add (x y : ℝ) : E (x + y) = E x * E y := by
  have h : ((2 * Real.pi * (x + y) : ℝ) : ℂ) * Complex.I
      = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold E
  rw [h, Complex.exp_add]

lemma E_zero : E 0 = 1 := by
  simp [E]

lemma E_nat (m : ℕ) : E (m : ℝ) = 1 := by
  have h : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
      = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  unfold E
  rw [h, Complex.exp_nat_mul_two_pi_mul_I]

lemma E_div_eq_one_iff (k n : ℕ) (hn : n ≠ 0) :
    E ((k : ℝ) / (n : ℝ)) = 1 ↔ n ∣ k := by
  have hcast : (((k : ℝ) / (n : ℝ) : ℝ) : ℂ) = (k : ℂ) / (n : ℂ) := by
    push_cast
    ring
  rw [E_eq, hcast, ← mul_div_assoc]
  exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hn


lemma filter_coprime_Icc_eq_range (q : ℕ) (hq : 2 ≤ q) :
    (Finset.Icc 0 q).filter (fun a => Nat.Coprime a q) =
      (Finset.range q).filter (fun a => Nat.Coprime a q) := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, ha⟩, hcop⟩
    have ha0 : a ≠ 0 := by
      intro h0
      subst h0
      rw [Nat.coprime_zero_left] at hcop
      omega
    have haq : a ≠ q := by
      intro h1
      rw [h1] at hcop
      have h3 : Nat.gcd q q = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
      rw [Nat.gcd_self] at h3
      omega
    omega
  · rintro ⟨ha, hcop⟩
    exact ⟨⟨Nat.zero_le a, by omega⟩, hcop⟩

lemma sum_E_range_mul (n k : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, E ((j : ℝ) * (k : ℝ) / (n : ℝ)) =
      if n ∣ k then (n : ℂ) else 0 := by
  have hn0 : n ≠ 0 := by omega
  have hr : ∀ j : ℕ, E ((j : ℝ) * (k : ℝ) / (n : ℝ)) = (E ((k : ℝ) / (n : ℝ))) ^ j := by
    intro j
    induction j with
    | zero => simp [E_zero]
    | succ j ih =>
      have h1 : ((j + 1 : ℕ) : ℝ) * (k : ℝ) / (n : ℝ)
          = ((j : ℝ) * (k : ℝ) / (n : ℝ)) + ((k : ℝ) / (n : ℝ)) := by
        push_cast
        ring
      rw [h1, E_add, ih, pow_succ]
  simp_rw [hr]
  by_cases hdiv : n ∣ k
  · rw [if_pos hdiv]
    have h1 : E ((k : ℝ) / (n : ℝ)) = 1 := (E_div_eq_one_iff k n hn0).mpr hdiv
    simp_rw [h1, one_pow]
    simp
  · rw [if_neg hdiv]
    have hne : E ((k : ℝ) / (n : ℝ)) ≠ 1 := fun h => hdiv ((E_div_eq_one_iff k n hn0).mp h)
    have hpow : (E ((k : ℝ) / (n : ℝ))) ^ n = 1 := by
      have h2 : E ((k : ℝ) / (n : ℝ))
          = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ))) := by
        rw [E_eq]
        push_cast
        ring
      rw [h2, ← Complex.exp_nat_mul]
      have h3 : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ)))
          = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
        calc (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ)))
            = (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * ((k : ℂ) / (n : ℂ))) := by ring
          _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by rw [mul_div_cancel₀ _ hnC]
          _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      rw [h3, Complex.exp_nat_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul_neg (E ((k : ℝ) / (n : ℝ))) n
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (Ne.symm hne))


lemma sum_moebius_divisors (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) = if m = 1 then 1 else 0 := by
  have hm0 : m ≠ 0 := by omega
  have hconv : ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)
      = ∑ x ∈ m.divisorsAntidiagonal,
          ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) x.fst) *
            ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.snd) := by
    refine Finset.sum_nbij (fun d => (d, Nat.div m d)) ?_ ?_ ?_ ?_
    · intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨Nat.mul_div_cancel' hdvd, hm0⟩
    · intro d1 _ d2 _ h
      exact congrArg Prod.fst h
    · intro x hx
      rcases x with ⟨a, b⟩
      have hx' : (a, b) ∈ m.divisorsAntidiagonal := Finset.mem_coe.mp hx
      rw [Nat.mem_divisorsAntidiagonal] at hx'
      have ha : 0 < a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        subst ha0
        rw [zero_mul] at hx'
        omega
      refine ⟨a, Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨⟨b, hx'.1.symm⟩, hm0⟩), ?_⟩
      have hx'' : a * b = m := by simpa using hx'.1
      have hb' : Nat.div (a * b) a = b := Nat.mul_div_cancel_left b ha
      simp only [Prod.fst, Prod.snd]
      rw [← hx'', hb']
    · intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have h1 : 0 < Nat.div m d := Nat.div_pos (Nat.le_of_dvd hm hdvd) hdpos
      dsimp only [Prod.fst, Prod.snd]
      have hz : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) (Nat.div m d)) = 1 := by
        rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne (by omega)]
        simp
      rw [hz, mul_one, ArithmeticFunction.intCoe_apply]
  rw [hconv, ← ArithmeticFunction.mul_apply, ArithmeticFunction.coe_moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]


lemma sum_moebius_indicator (a q : ℕ) (hq : 1 ≤ q) :
    ∑ d ∈ (q.divisors).filter (fun d => d ∣ a), ((ArithmeticFunction.moebius d : ℤ) : ℂ)
      = if Nat.Coprime a q then 1 else 0 := by
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  have hpos : 0 < Nat.gcd a q := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right a q) hqpos
  have hdiv : (Nat.gcd a q).divisors = (q.divisors).filter (fun d => d ∣ a) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨hd, -⟩
      have hd' := Nat.dvd_gcd_iff.mp hd
      exact ⟨⟨hd'.2, hq0⟩, hd'.1⟩
    · rintro ⟨⟨hdq, -⟩, hda⟩
      exact ⟨Nat.dvd_gcd_iff.mpr ⟨hda, hdq⟩, hpos.ne'⟩
  rw [← hdiv, sum_moebius_divisors (Nat.gcd a q) (by omega)]

lemma sum_indicator_mul (q k : ℕ) (hq : 1 ≤ q) (a : ℕ) :
    (if Nat.Coprime a q then E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0)
      = ∑ d ∈ q.divisors, if d ∣ a then
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0 := by
  by_cases hcop : Nat.Coprime a q
  · rw [if_pos hcop]
    have h2 : ∑ d ∈ (q.divisors).filter (fun d => d ∣ a),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) = 1 := by
      have h3 := sum_moebius_indicator a q hq
      rwa [if_pos hcop] at h3
    have h4 : ∑ d ∈ q.divisors,
        (if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) = 1 := by
      rw [← Finset.sum_filter]
      exact h2
    calc E ((a : ℝ) * (k : ℝ) / (q : ℝ))
        = (∑ d ∈ q.divisors,
            if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
            E ((a : ℝ) * (k : ℝ) / (q : ℝ)) := by rw [h4, one_mul]
      _ = ∑ d ∈ q.divisors, if d ∣ a then
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro d _
          split_ifs <;> ring
  · rw [if_neg hcop]
    have h2 : ∑ d ∈ (q.divisors).filter (fun d => d ∣ a),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) = 0 := by
      have h3 := sum_moebius_indicator a q hq
      rwa [if_neg hcop] at h3
    have h4 : ∑ d ∈ q.divisors,
        (if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) = 0 := by
      rw [← Finset.sum_filter]
      exact h2
    calc (0 : ℂ)
        = (∑ d ∈ q.divisors,
            if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
            E ((a : ℝ) * (k : ℝ) / (q : ℝ)) := by rw [h4, zero_mul]
      _ = ∑ d ∈ q.divisors, if d ∣ a then
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro d _
          split_ifs <;> ring


lemma cR_eq_sum_divisors (q k : ℕ) (hq : 2 ≤ q) :
    cR q k = ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      (if Nat.div q d ∣ k then ((Nat.div q d : ℕ) : ℂ) else 0) := by
  have hq1 : 1 ≤ q := by omega
  have hS : (Finset.Icc 0 q).filter (fun a => Nat.Coprime a q) =
      (Finset.range q).filter (fun a => Nat.Coprime a q) := filter_coprime_Icc_eq_range q hq
  unfold cR
  rw [hS, Finset.sum_filter]
  have h1 : ∀ a ∈ Finset.range q,
      (if Nat.Coprime a q then E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0)
        = ∑ d ∈ q.divisors, if d ∣ a then
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0 := by
    intro a _
    exact sum_indicator_mul q k hq1 a
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro d hd
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hmul : q = d * Nat.div q d := (Nat.mul_div_cancel' hdq).symm
  have hn : 1 ≤ Nat.div q d := Nat.div_pos (Nat.le_of_dvd hq1 hdq) hdpos
  have hinner : ∑ a ∈ (Finset.range q).filter (fun a => d ∣ a),
      E ((a : ℝ) * (k : ℝ) / (q : ℝ)) =
      ∑ j ∈ Finset.range (Nat.div q d),
        E ((j : ℝ) * (k : ℝ) / ((Nat.div q d : ℕ) : ℝ)) := by
    refine Finset.sum_nbij (fun a => Nat.div a d) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      rw [Finset.mem_range]
      have e1 : d * Nat.div a d = a := Nat.mul_div_cancel' ha.2
      have e2 : d * Nat.div q d = q := Nat.mul_div_cancel' hdq
      have hlt : d * Nat.div a d < d * Nat.div q d := by
        rw [e1, e2]
        exact ha.1
      exact (Nat.mul_lt_mul_left hdpos).mp hlt
    · intro a1 ha1 a2 ha2 h
      have h1 : d ∣ a1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha1)).2
      have h2 : d ∣ a2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha2)).2
      have e1 : d * Nat.div a1 d = a1 := Nat.mul_div_cancel' h1
      have e2 : d * Nat.div a2 d = a2 := Nat.mul_div_cancel' h2
      have h' : Nat.div a1 d = Nat.div a2 d := h
      rw [← e1, ← e2, h']
    · intro b hb
      have hb' : b ∈ Finset.range (Nat.div q d) := Finset.mem_coe.mp hb
      rw [Finset.mem_range] at hb'
      refine ⟨d * b, Finset.mem_coe.mpr ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, dvd_mul_right d b⟩
        rw [hmul]
        exact (Nat.mul_lt_mul_left hdpos).mpr hb'
      · exact Nat.mul_div_cancel_left b hdpos
    · intro a ha
      have hda : d ∣ a := (Finset.mem_filter.mp ha).2
      have h1 : d * Nat.div a d = a := Nat.mul_div_cancel' hda
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
      have hnR : ((Nat.div q d : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : Nat.div q d ≠ 0)
      have hmulR : (q : ℝ) = (d : ℝ) * ((Nat.div q d : ℕ) : ℝ) := by exact_mod_cast hmul
      have h1R : (a : ℝ) = (d : ℝ) * ((Nat.div a d : ℕ) : ℝ) := by exact_mod_cast h1.symm
      congr 1
      rw [hmulR, h1R]
      field_simp
  rw [hinner, sum_E_range_mul (Nat.div q d) k hn]



end RamanujanDivisorExpansion
open Finset RamanujanDivisorExpansion
private theorem abs_phase (q k:ℕ) (hq:0 < q) :
    (∑ d ∈ (q.gcd k).divisors, (d:ℂ)*(ArithmeticFunction.moebius (q/d):ℂ)) =
      ∑ b ∈ (range q).filter (Nat.Coprime · q), E ((b:ℝ)*k/q) := by
  classical
  by_cases h1:q=1
  · subst q; simp [E]
  have hq2 : 2 ≤ q := by omega
  symm
  calc
    _ = cR q k := by rw [cR,filter_coprime_Icc_eq_range q hq2]
    _ = _ := cR_eq_sum_divisors q k hq2
    _ = ∑ d ∈ q.divisors, (fun t : ℕ => if t ∣ k then (t:ℂ)*(ArithmeticFunction.moebius (q/t):ℂ) else 0) (q/d) := by
      apply sum_congr rfl
      intro d hd
      by_cases hh : q/d ∣ k
      · simp [hh,(show Nat.div q d ∣ k from hh),Nat.div_div_self (Nat.mem_divisors.mp hd).1 hq.ne',mul_comm] <;> exact Or.inl rfl
      · simp [hh,(show ¬ Nat.div q d ∣ k from hh)]
    _ = ∑ d ∈ q.divisors, if d ∣ k then (d:ℂ)*(ArithmeticFunction.moebius (q/d):ℂ) else 0 := Nat.sum_div_divisors q (fun t : ℕ => if t ∣ k then (t:ℂ)*(ArithmeticFunction.moebius (q/t):ℂ) else 0)
    _ = _ := by
      rw [←sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext d
      simp only [mem_filter,Nat.mem_divisors,Nat.gcd_ne_zero_left hq.ne',hq.ne',ne_eq,not_false_eq_true,and_true]
      exact ⟨fun ⟨u,v⟩ => Nat.dvd_gcd u v,fun h => ⟨h.trans (Nat.gcd_dvd_left ..),h.trans (Nat.gcd_dvd_right ..)⟩⟩

private lemma conj_phase (x:ℝ) : starRingEnd ℂ (E x) = E (-x) := by
  unfold E
  rw [←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring_nf

theorem Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let c := fun (q : ℕ) (n : ℤ) =>
      ∑ d ∈ (q.gcd n.natAbs).divisors, (d : ℂ) * (ArithmeticFunction.moebius (q/d) : ℂ)
    let g := fun (R n : ℕ) =>
      ∑ r ∈ Finset.Icc 1 R, (ArithmeticFunction.moebius r : ℂ) * c r (n : ℤ)/(r.totient : ℂ)
    let u := fun (q n : ℕ) =>
      if n.Coprime q then (q : ℂ)/(q.totient : ℂ) else 0
    ∀ (q : ℕ) (n : ℤ), 0 < q →
      c q n = ∑ b ∈ (Finset.range q).filter (Nat.Coprime · q),
        e ((b : ℝ)*(n : ℝ)/(q : ℝ))) := by
  classical
  intro e c g u q n hq
  cases n with
  | ofNat k => change (∑ d ∈ (q.gcd k).divisors, (d:ℂ)*(ArithmeticFunction.moebius (q/d):ℂ)) = ∑ b ∈ (range q).filter (Nat.Coprime · q), E ((b:ℝ)*((k:ℤ):ℝ)/q)
               simpa only [Int.cast_natCast] using abs_phase q k hq
  | negSucc k =>
    have hh := congrArg (starRingEnd ℂ) (abs_phase q (k+1) hq)
    simp only [map_sum,map_mul,map_natCast,map_intCast,conj_phase] at hh
    change (∑ d ∈ (q.gcd (k+1)).divisors, (d:ℂ)*(ArithmeticFunction.moebius (q/d):ℂ)) =
      ∑ b ∈ (range q).filter (Nat.Coprime · q), E ((b:ℝ)*(Int.negSucc k:ℤ)/q)
    rw [hh]
    apply sum_congr rfl
    intro b _
    congr 1
    push_cast
    ring
end

section
open Finset Real Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptoticAux
namespace MVTail
noncomputable def ratio (n : ℕ) : ℝ := (n:ℝ)/n.totient
lemma ratio_nonneg (n : ℕ) : 0 ≤ ratio n := by unfold ratio; positivity
lemma ratio_le_card {n : ℕ} (hn : 0<n) : ratio n ≤ n.divisors.card := by
  apply (div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hn : (0:ℝ)<n.totient)).mpr
  exact_mod_cast (show n ≤ n.divisors.card*n.totient by
    calc
      _ = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
      _ ≤ ∑ _d ∈ n.divisors, n.totient := sum_le_sum (fun d hd => Nat.le_of_dvd (Nat.totient_pos.mpr hn)
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
      _ = _ := by simp)
lemma mean_ratio : ∃ C : ℝ, 0<C ∧ ∀ T : ℕ, ∑ n ∈ Icc 1 T, (ratio n)^2 ≤ C*T := by
  obtain ⟨D,hD,H⟩ := Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound (1/8) (by norm_num)
  let U := fun n : ℕ => (n:ℝ)^(-(3/2:ℝ))
  let V := fun n : ℕ => (n:ℝ)^(-(5/4:ℝ))
  have hU : Summable U := summable_nat_rpow.mpr (by norm_num)
  have hV : Summable V := summable_nat_rpow.mpr (by norm_num)
  have u0 (n : ℕ) : 0≤U n := Real.rpow_nonneg (by positivity) _
  have v0 (n : ℕ) : 0≤V n := Real.rpow_nonneg (by positivity) _
  let W := fun d : ℕ => sqfreeWeight d ^ 2 * (d:ℝ)^(3/2:ℝ)
  have w0 (n : ℕ) : 0≤W n := by dsimp [W]; positivity
  have point (n : ℕ) (hn : 0<n) : ratio n ^ 2 ≤ (∑' k, U k) * ∑ d ∈ n.divisors, W d := by
    rw [ratio,← sum_divisors_sqfreeWeight n hn]
    apply (sum_sq_le_sum_mul_sum_of_sq_le_mul n.divisors (fun i _ => u0 i) (fun i _ => w0 i) ?_).trans
    · exact mul_le_mul_of_nonneg_right (hU.sum_le_tsum _ (fun i _ => u0 i)) (sum_nonneg (fun i _ => w0 i))
    · intro d hd
      have dp : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_mem_divisors hd
      dsimp [U,W]
      rw [Real.rpow_neg dp.le]
      field_simp <;> rfl
  have weight (d : ℕ) (hd : 0<d) : W d / d ≤ D^2 * V d := by
    have dp : (0:ℝ)<d := by exact_mod_cast hd
    have hp : (0:ℝ)<d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
    have hh := (ratio_le_card hd).trans (H d)
    change (d:ℝ)/d.totient ≤ _ at hh
    have hsw : sqfreeWeight d ≤ D*(d:ℝ)^(1/8:ℝ)/d := by
      apply (sqfreeWeight_le_inv_totient d).trans
      apply (le_div_iff₀ dp).mpr
      simpa [div_eq_mul_inv,mul_comm] using hh
    calc
      _ ≤ (D*(d:ℝ)^(1/8:ℝ)/d)^2*(d:ℝ)^(3/2:ℝ)/d := by
        dsimp [W]; gcongr; exact sqfreeWeight_nonneg d
      _ = _ := by
        dsimp [V]; rw [div_pow,mul_pow,← Real.rpow_mul_natCast dp.le]
        have h : (d:ℝ)^((1/8:ℝ)*(2:ℕ)) * (d:ℝ)^(3/2:ℝ) = (d:ℝ)^(-(5/4:ℝ)) * d^3 := by
          rw [← Real.rpow_add dp,← Real.rpow_natCast (d:ℝ) 3,← Real.rpow_add dp]; norm_num
        field_simp
        norm_num at h ⊢
        linear_combination h
  let C := (∑' k,U k)*D^2*(∑' k,V k)
  have hC : 0≤C := mul_nonneg (mul_nonneg (tsum_nonneg u0) (sq_nonneg _)) (tsum_nonneg v0)
  refine ⟨C+1,by linarith,?_⟩
  intro T
  calc
    _ ≤ ∑ n ∈ Icc 1 T, (∑' k,U k) * ∑ d ∈ n.divisors, W d := sum_le_sum (fun n hn => point n (mem_Icc.mp hn).1)
    _ = (∑' k,U k) * ∑ d ∈ Icc 1 T, ((T/d:ℕ):ℝ)*W d := by
      rw [← mul_sum,sum_Icc_divisors_swap T (fun d _ => W d)]; simp
    _ ≤ (∑' k,U k) * ∑ d ∈ Icc 1 T, (T:ℝ)*(D^2 * V d) := by
      apply mul_le_mul_of_nonneg_left _ (tsum_nonneg u0); apply sum_le_sum; intro d hd
      calc
        _ ≤ ((T:ℝ)/d)*W d := mul_le_mul_of_nonneg_right Nat.cast_div_le (w0 _)
        _ = (T:ℝ)*(W d/d) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (weight _ (mem_Icc.mp hd).1) (by positivity)
    _ ≤ C*T := by
      simp_rw [← mul_sum]
      change _ ≤ ((∑' k,U k)*D^2*(∑' k,V k))*T
      have hh := mul_le_mul_of_nonneg_left (hV.sum_le_tsum (Icc 1 T) (fun i _ => v0 i))
        (show 0 ≤ (∑' k,U k)*D^2*(T:ℝ) from mul_nonneg (mul_nonneg (tsum_nonneg u0) (sq_nonneg D)) (Nat.cast_nonneg T))
      convert hh using 1 <;> ring
    _ ≤ _ := by gcongr; linarith
end MVTail
end

section
open Finset Real BinaryRamanujanEuler
open Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptoticAux
namespace MVTail
lemma ratio_mul {d m : ℕ} (hd : 0<d) (hm : 0 < m) : ratio (d*m) ≤ ratio d * ratio m := by
  unfold ratio
  rw [div_mul_div_comm,Nat.cast_mul]
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.mul_pos (Nat.totient_pos.mpr hd) (Nat.totient_pos.mpr hm))
    (by exact_mod_cast Nat.totient_super_multiplicative d m)
lemma ram_weight (q N : ℕ) (hq : 0<q) :
    (q:ℝ)^2 * |a N q| ≤ ∑ d ∈ q.divisors, if d ∣ N then (d:ℝ)*(ratio q)^2 else 0 := by
  unfold a
  by_cases hs : Squarefree q
  · rw [if_pos hs,abs_div,abs_of_nonneg (sq_nonneg (q.totient:ℝ)),← sum_filter,← sum_mul]
    have hc : |c q N| ≤ ∑ d ∈ q.divisors.filter (fun d => d ∣ N), (d:ℝ) := by
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum; intro d _
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      simpa using mul_le_mul_of_nonneg_left (show |(ArithmeticFunction.moebius (q/d):ℝ)|≤1 by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=q/d)) (Nat.cast_nonneg d : (0:ℝ)≤_)
    calc
      _ = |c q N| *(ratio q)^2 := by unfold ratio; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  · rw [if_neg hs,abs_zero,mul_zero]
    exact sum_nonneg (fun d _ => by split_ifs <;> positivity)

theorem weighted_mean (ε : ℝ) (he : 0<ε) : ∃ K : ℝ, 0<K ∧ ∀ N T : ℕ, 0<N →
    ∑ q ∈ Icc 1 T, (q:ℝ)^2*|a N q| ≤ K*(N:ℝ)^ε*T := by
  obtain ⟨C,hC,hmean⟩ := mean_ratio
  obtain ⟨D,hD,H⟩ := Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound (ε/3) (by positivity)
  refine ⟨C*D^3,by positivity,?_⟩
  intro N T hn
  let V := (N.divisors.card:ℝ)
  have v0 : 0≤V := Nat.cast_nonneg _
  have inner (d : ℕ) (hd : d∈Icc 1 T) (hdn : d∣N) :
      ∑ m ∈ Icc 1 (T/d), (d:ℝ)*ratio (d*m)^2 ≤ C*T*V^2 := by
    have hd0 := (mem_Icc.mp hd).1
    have hV : ratio d ≤ V := (ratio_le_card hd0).trans (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hn.ne' hdn)))
    calc
      _ ≤ ∑ m ∈ Icc 1 (T/d), ((d:ℝ)*V^2)*(ratio m)^2 := by
        apply sum_le_sum; intro m hm
        have hx := (ratio_mul hd0 (mem_Icc.mp hm).1).trans (mul_le_mul_of_nonneg_right hV (ratio_nonneg m))
        rw [mul_assoc,← mul_pow]; gcongr
        exact ratio_nonneg _
      _ = ((d:ℝ)*V^2)*(∑ m ∈ Icc 1 (T/d), (ratio m)^2) := (mul_sum ..).symm
      _ ≤ ((d:ℝ)*V^2)*(C*((T/d:ℕ):ℝ)) := mul_le_mul_of_nonneg_left (hmean _) (by positivity)
      _ ≤ C*T*V^2 := by
        have hle : (d:ℝ)*((T/d:ℕ):ℝ)≤T := by exact_mod_cast Nat.mul_div_le T d
        nlinarith only [mul_le_mul_of_nonneg_right hle (mul_nonneg hC.le (sq_nonneg V))]
  calc
    _ ≤ ∑ q ∈ Icc 1 T, ∑ d ∈ q.divisors, if d ∣ N then (d:ℝ)*ratio q^2 else 0 :=
      sum_le_sum (fun q hq => ram_weight _ _ (mem_Icc.mp hq).1)
    _ = ∑ d ∈ Icc 1 T, ∑ m ∈ Icc 1 (T/d), if d ∣ N then (d:ℝ)*ratio (d*m)^2 else 0 := by
      rw [← sum_Icc_divisors_swap]
      apply sum_congr rfl; intro q hq
      apply sum_congr rfl; intro d hd
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    _ ≤ ∑ d ∈ Icc 1 T, if d ∣ N then C*T*V^2 else 0 := by
      apply sum_le_sum; intro d hd
      by_cases hh : d ∣ N <;> simp [hh,inner d hd]
    _ ≤ V*(C*T*V^2) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      gcongr
      apply Nat.cast_le.mpr
      exact card_le_card (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hn.ne'⟩)
    _ ≤ _ := by
      have hx := pow_le_pow_left₀ v0 (H N) 3
      rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _),show ε/3*(3:ℕ)=ε by push_cast; ring] at hx
      nlinarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg hC.le (Nat.cast_nonneg T))]
end MVTail
end

section
open Finset Real Filter Topology BinaryRamanujanEuler
namespace MVTail
noncomputable def singular (N : ℕ) : ℝ :=
  2*(∏' p,base p)*∏ p ∈ N.primeFactors.filter (fun p => 2<p), ((p:ℝ)-1)/((p:ℝ)-2)
lemma prime_factors_two (N : ℕ) (hn : 0<N) :
    (2*N).primeFactors.filter (fun p => 2<p) = N.primeFactors.filter (fun p => 2<p) := by
  ext p
  simp only [mem_filter,Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp,hd,_⟩,hl⟩
    exact ⟨⟨hp,(hp.dvd_mul.mp hd).resolve_left (fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega),hn.ne'⟩,hl⟩
  · rintro ⟨⟨hp,hd,_⟩,hl⟩
    exact ⟨⟨hp,hd.trans (dvd_mul_left N 2),by positivity⟩,hl⟩
lemma series_spec {N : ℕ} (hn : 0<N) : HasSum (fun k => a (2*N) (k+1)) (singular N) := by
  have ⟨hs,he⟩ := Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanSeriesEulerProduct (2*N) (by omega) (even_two_mul N)
  change Summable (fun k => a (2*N) (k+1)) at hs
  change (∑' k, a (2*N) (k+1)) = 2*(∏' p,base p)*_ at he
  rw [prime_factors_two N hn] at he
  unfold singular
  rw [← he]
  exact hs.hasSum
lemma cos_eq (N q : ℕ) (hq : 0<q) :
    (∑ b ∈ (Icc 1 q).filter (fun b => b.Coprime q), Real.cos (2*Real.pi*b*(2*(N:ℝ))/q)) = c q (2*N) := by
  classical
  by_cases hq1 : q=1
  · subst q
    simp [c,show 2*Real.pi*(2*(N:ℝ)) = ((2*N:ℕ):ℝ)*(2*Real.pi) by push_cast; ring]
    have hp := Real.cos_nat_mul_two_pi (2*N)
    push_cast at hp
    rw [hp]
    simp [sum_filter]
  have hh := Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity q ((2*N:ℕ):ℤ) hq
  have hset : (Icc 1 q).filter (fun b => b.Coprime q) = (range q).filter (Nat.Coprime · q) := by
    ext b
    simp only [mem_filter,mem_range,mem_Icc]
    constructor
    · rintro ⟨⟨_,hb⟩,hc⟩
      exact ⟨lt_of_le_of_ne hb (fun he => by subst b; simp_all),hc⟩
    · rintro ⟨hb,hc⟩
      have hb0 : b ≠ 0 := by
        intro he
        subst b
        exact hq1 (by simpa using hc)
      exact ⟨⟨by omega,hb.le⟩,hc⟩
  rw [hset]
  have hd : (q.gcd (2*N)).divisors = q.divisors.filter (fun d => d ∣ 2*N) := by
    ext d
    simp [Nat.mem_divisors,hq.ne',(Nat.gcd_pos_of_pos_left (2*N) hq).ne',Nat.dvd_gcd_iff]
  have H := congrArg Complex.re hh
  simp only [Int.natAbs_natCast,hd,Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero] at H
  unfold c
  rw [H]
  apply sum_congr rfl; intro b hb
  rw [Complex.exp_ofReal_mul_I_re]
  push_cast
  congr 1 <;> ring
end MVTail
end

section
open BinaryRamanujanEuler Finset Real Filter Topology
namespace MVTail
lemma base_converges : Multipliable base := by
  let v := fun p : ℕ => if p=2 then 0 else W 1 p
  have hv : Summable v := (normW (N:=1) (by decide)).of_norm_bounded (fun p => by
    by_cases h : p=2 <;> simp [v,h])
  have he (p : ℕ) : 1+v p = base p := by
    by_cases hp : p.Prime
    · by_cases h2 : p=2
      · subst p; norm_num [v,base]
      · have h : 2<p := lt_of_le_of_ne hp.two_le (Ne.symm h2)
        have hd : ¬p ∣ 1 := fun hh => hp.ne_one (Nat.dvd_one.mp hh)
        simp [v,base,W,hp,h2,h,hp.ne_one,sub_eq_add_neg,div_eq_mul_inv]
    · by_cases h : p=2
      · subst p; exact (hp Nat.prime_two).elim
      · simp [v,base,W,hp,h]
  exact (Real.multipliable_one_add_of_summable hv).congr he

theorem cutoff_limit (N : ℕ) (hn : 2≤N) (δ : ℝ) (hδ : 0<δ) :
    ∃ P₀ : ℕ, 3≤P₀ ∧ ∀ P≥P₀,
      |2 * (∏ p ∈ (Icc 3 P).filter Nat.Prime, (1-1/((p:ℝ)-1)^2)) *
         (∏ p ∈ (Icc 3 P).filter (fun p => p.Prime ∧ p ∣ N), ((p:ℝ)-1)/((p:ℝ)-2)) -
       2*(∏' p,base p)*(∏ p ∈ N.primeFactors.filter (fun p => 2<p), ((p:ℝ)-1)/((p:ℝ)-2))| < δ := by
  let E := fun P : ℕ => ∏ p ∈ (Icc 3 P).filter Nat.Prime, (1-1/((p:ℝ)-1)^2)
  let B := ∏ p ∈ N.primeFactors.filter (fun p => 2<p), ((p:ℝ)-1)/((p:ℝ)-2)
  have heq (P : ℕ) : E P = ∏ p ∈ range (P+1),base p := by
    let F := (Icc 3 P).filter Nat.Prime
    have hi : F ⊆ range (P+1) := by intro p hp; exact mem_range.mpr (by have := (mem_Icc.mp (mem_filter.mp hp).1).2; omega)
    calc
      _ = ∏ p ∈ F,base p := by
        apply prod_congr rfl; intro p hp
        obtain ⟨hmem,hp'⟩ := mem_filter.mp hp
        have h3 := (mem_Icc.mp hmem).1
        simp [base,hp',show 2<p by omega]
      _ = _ := prod_subset hi (by
        intro p hp hf
        have H : ¬(p.Prime ∧ 2<p) := by
          rintro ⟨h1,h2⟩
          exact hf (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by have := mem_range.mp hp; omega⟩,h1⟩)
        simp [base,H])
  have hlim : Tendsto E atTop (𝓝 (∏' p,base p)) := by
    simp_rw [show E = (fun P => ∏ p ∈ range (P+1),base p) from funext heq]
    exact base_converges.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  have hh := ((tendsto_const_nhds (x:=(2:ℝ))).mul hlim).mul (tendsto_const_nhds (x:=B))
  obtain ⟨P₀,hP⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hh) δ hδ)
  refine ⟨max 3 (max N P₀), le_max_left ..,?_⟩
  intro P hP'
  have hpN : N≤P := (le_max_left N P₀).trans ((le_max_right ..).trans hP')
  have hp₀ : P₀≤P := (le_max_right N P₀).trans ((le_max_right ..).trans hP')
  have hset : (Icc 3 P).filter (fun p => p.Prime ∧ p ∣ N) = N.primeFactors.filter (fun p => 2<p) := by
    ext p
    simp only [mem_filter,mem_Icc,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨h1,_⟩,h2,h3⟩; exact ⟨⟨h2,h3,by omega⟩,by omega⟩
    · rintro ⟨⟨h1,h2,_⟩,h3⟩; exact ⟨⟨by omega,(Nat.le_of_dvd (by omega) h2).trans hpN⟩,h1,h2⟩
  rw [hset]
  exact hP P hp₀
end MVTail
end

section
open Finset Filter Topology
namespace MVTail
lemma tail_from_mean (f : ℕ → ℝ) (C : ℝ) (hc : 0≤C)
    (H : ∀ T : ℕ, ∑ q ∈ Icc 1 T, (q:ℝ)^2 * |f q| ≤ C*T)
    (Q T : ℕ) (hq : 0<Q) : ∑ q ∈ Ioc Q T, |f q| ≤ 4*C/Q := by
  have block (B : ℕ) (hb : 0<B) : (∑ q ∈ Ioc B (2*B), |f q|) ≤ 2*C/B := by
    have bp : (0:ℝ)<B := by exact_mod_cast hb
    have h1 : (B:ℝ)^2*(∑ q ∈ Ioc B (2*B), |f q|) ≤ C*(2*B:ℕ) := by
      rw [mul_sum]
      apply le_trans _ (H (2*B))
      calc
        _ ≤ ∑ q ∈ Ioc B (2*B), (q:ℝ)^2*|f q| := by
          apply sum_le_sum; intro q h; gcongr; exact_mod_cast (mem_Ioc.mp h).1.le
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun q h => mem_Icc.mpr ⟨by have := (mem_Ioc.mp h).1; omega,(mem_Ioc.mp h).2⟩) (by intros; positivity)
    push_cast at h1
    apply (le_div_iff₀ bp).mpr
    exact le_of_mul_le_mul_left (a:= (B:ℝ)) (by linarith only [h1]) bp
  have dyad (j : ℕ) : ∑ q ∈ Ioc Q (2^j*Q), |f q| ≤ 4*C/Q-4*C/((2^j*Q:ℕ):ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      let B := 2^j*Q
      have hb : 0<B := Nat.mul_pos (by positivity) hq
      have hbQ : Q≤B := Nat.le_mul_of_pos_left Q (by positivity)
      have he : 2^(j+1)*Q = 2*B := by dsimp [B]; ring
      rw [he,← Ioc_union_Ioc_eq_Ioc hbQ (show B≤2*B by omega),sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
      apply (add_le_add ih (block B hb)).trans
      change 4*C/Q-4*C/(B:ℝ)+2*C/(B:ℝ) ≤ 4*C/Q-4*C/((2*B:ℕ):ℝ)
      push_cast
      apply le_of_eq; ring
  let j := T
  have hj : T < 2^j := T.lt_two_pow_self
  apply le_trans (sum_le_sum_of_subset_of_nonneg (s:=Ioc Q T) (t:=Ioc Q (2^j*Q)) ?_ (by intros; positivity)) 
  · exact (dyad j).trans (sub_le_self _ (by positivity))
  · intro x hx
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, (mem_Ioc.mp hx).2.trans (hj.le.trans (Nat.le_mul_of_pos_right _ hq))⟩

lemma partial_error (f : ℕ → ℝ) (C S : ℝ) (hc : 0≤C)
    (H : ∀ T : ℕ, ∑ q ∈ Icc 1 T, (q:ℝ)^2 * |f q| ≤ C*T)
    (hS : HasSum (fun k : ℕ => f (k+1)) S) (Q : ℕ) (hq : 0<Q) :
    |(∑ q ∈ Icc 1 Q, f q)-S| ≤ 4*C/Q := by
  have hlim : Tendsto (fun T => ∑ q ∈ Ioc 0 T, f q) atTop (𝓝 S) := by
    convert hS.tendsto_sum_nat using 1
    ext T
    rw [show Ioc 0 T = Ico (0+1) (T+1) by ext n; simp only [mem_Ioc,mem_Ico]; omega, ← Finset.sum_Ico_add' (fun n => f n) 0 T 1, Nat.Ico_zero_eq_range]
  have hlim' := ((tendsto_const_nhds (x := ∑ q ∈ Ioc 0 Q,f q)).sub hlim).abs
  have hmain : |(∑ q ∈ Ioc 0 Q,f q)-S| ≤ 4*C/Q := by
    apply le_of_tendsto hlim'
    filter_upwards [eventually_ge_atTop Q] with T hT
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le Q) hT,sum_union (Ioc_disjoint_Ioc_of_le le_rfl),sub_add_cancel_left,abs_neg]
    exact (abs_sum_le_sum_abs ..).trans (tail_from_mean f C hc H Q T hq)
  rwa [show Icc 1 Q = Ioc 0 Q by ext n; simp only [mem_Icc,mem_Ioc]; omega]
end MVTail
end

section
theorem Conjectures.Goldbach.MontgomeryVaughan1975TruncatedSingularSeriesTail : (letI := Classical.propDecidable;
∃ (S_hl : ℕ → ℝ),
  (∀ (N : ℕ) (δ : ℝ), 2 ≤ N → 0 < δ →
    ∃ (P₀ : ℕ), 3 ≤ P₀ ∧ ∀ (P : ℕ), P₀ ≤ P →
      |2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime,
              (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
           (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ (p ∣ N)),
              (((p : ℝ) - 1) / ((p : ℝ) - 2))) -
       S_hl N| < δ) ∧
  (∀ (ε : ℝ), 0 < ε →
    ∃ (C : ℝ), 0 < C ∧
      ∀ (N Q : ℕ), 2 ≤ N → 1 ≤ Q →
        |(∑ q ∈ Finset.Icc 1 Q,
            ((((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2) /
             ((Nat.totient q : ℝ) ^ 2)) *
            (∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q),
              Real.cos (2 * Real.pi * (a : ℝ) * (2 * (N : ℝ)) / (q : ℝ)))) -
         S_hl N| ≤
          C * (((2 * N : ℕ) : ℝ) ^ ε) / (Q : ℝ))) := by
  classical
  refine ⟨MVTail.singular, ?_, ?_⟩
  · intro N δ hN hδ
    obtain ⟨P₀,h3,H⟩ := MVTail.cutoff_limit N hN δ hδ
    refine ⟨P₀,h3,?_⟩
    intro P hp
    convert H P hp using 1 <;> unfold MVTail.singular <;> congr!
  · intro ε he
    obtain ⟨K,hK,H⟩ := MVTail.weighted_mean ε he
    refine ⟨4*K,by positivity,?_⟩
    intro N Q hN hQ
    have hup := MVTail.partial_error (BinaryRamanujanEuler.a (2*N)) (K*((2*N:ℕ):ℝ)^ε)
      (MVTail.singular N) (by positivity) (fun T => H (2*N) T (by omega))
      (MVTail.series_spec (by omega)) Q hQ
    rw [mul_assoc]
    apply le_trans _ hup
    apply le_of_eq
    congr 2
    apply Finset.sum_congr rfl
    intro q hq
    have hh := MVTail.cos_eq N q (Finset.mem_Icc.mp hq).1
    conv_lhs =>
      rhs
      equals BinaryRamanujanEuler.c q (2*N) => convert hh using 1 <;> congr!

    unfold BinaryRamanujanEuler.a
    by_cases h : Squarefree q
    · rw [if_pos h,show ((ArithmeticFunction.moebius q:ℤ):ℝ)^2=1 by exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree h]
      ring
    · simp [h,ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
end
