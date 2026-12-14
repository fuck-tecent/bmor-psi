import Mathlib
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface







namespace Conjectures.Goldbach.Maynard11over21

open Finset Filter
open scoped BigOperators Classical

noncomputable section



private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have hProdNn : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    calc
      f a * ∏ i ∈ t, f i ≤ 1 * ∏ i ∈ t, f i := mul_le_mul_of_nonneg_right (h1 a (Finset.mem_insert_self a t)) hProdNn
      _ = ∏ i ∈ t, f i := one_mul _
      _ ≤ 1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_le_prod_nn {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact mul_le_mul (hle a (Finset.mem_insert_self a t))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      ((h0 a (Finset.mem_insert_self a t)).trans (hle a (Finset.mem_insert_self a t)))


private lemma cube_succ_le_eight_mul_two_pow (e : ℕ) : (e + 1) ^ 3 ≤ 8 * 2 ^ e := by
  induction e with
  | zero => norm_num
  | succ k ih =>
    rcases lt_or_ge k 4 with hk | hk
    · interval_cases k <;> norm_num
    · have h1 : (k + 2) ^ 3 ≤ 2 * (k + 1) ^ 3 := by
        have hk4 : (4 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
        have hfact : 2 * ((k + 1 : ℤ) ^ 3) - (k + 2 : ℤ) ^ 3 =
            ((k : ℤ) - 4) * ((k : ℤ) ^ 2 + 4 * (k : ℤ) + 10) + 34 := by ring
        have hquad : 0 ≤ (k : ℤ) ^ 2 + 4 * (k : ℤ) + 10 := by nlinarith
        have hdiff : 0 ≤ 2 * ((k + 1 : ℤ) ^ 3) - (k + 2 : ℤ) ^ 3 := by
          rw [hfact]
          have hmul : 0 ≤ ((k : ℤ) - 4) * ((k : ℤ) ^ 2 + 4 * (k : ℤ) + 10) :=
            mul_nonneg (by omega) hquad
          linarith
        have : ((k + 2 : ℤ) ^ 3) ≤ 2 * ((k + 1 : ℤ) ^ 3) := by linarith
        exact_mod_cast this
      calc
        (k + 1 + 1) ^ 3 = (k + 2) ^ 3 := by ring
        _ ≤ 2 * (k + 1) ^ 3 := h1
        _ ≤ 2 * (8 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
        _ = 8 * 2 ^ (k + 1) := by rw [pow_succ]; ring


lemma divisors_card_le_16_rpow_third {m : ℕ} (hm : 1 ≤ m) :
    (m.divisors.card : ℝ) ≤ 16 * (m : ℝ) ^ ((1 : ℝ) / 3) := by
  have hm0 : m ≠ 0 := by omega
  have hCard : m.divisors.card = ∏ p ∈ m.primeFactors, (m.factorization p + 1) :=
    Nat.card_divisors hm0
  have hProdM : (m : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) ^ (m.factorization p)) := by
    have hnat : m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
      rw [Finsupp.prod, Nat.support_factorization]
    calc
      (m : ℝ) = ((∏ p ∈ m.primeFactors, p ^ (m.factorization p) : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = ∏ p ∈ m.primeFactors, ((p : ℝ) ^ (m.factorization p)) := by push_cast; rfl
  have hRpow : (m : ℝ) ^ ((1 : ℝ) / 3) =
      ∏ p ∈ m.primeFactors, ((p : ℝ) ^ ((1 : ℝ) / 3)) ^ (m.factorization p) := by
    rw [hProdM, finset_prod_rpow _ _ _ (fun _ _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg p),
      ← Real.rpow_natCast ((p : ℝ) ^ ((1 : ℝ) / 3)), ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
  have hPrime : ∀ p ∈ m.primeFactors,
      ((m.factorization p + 1 : ℕ) : ℝ) ≤
        (if p < 8 then (2 : ℝ) else 1) * ((p : ℝ) ^ ((1 : ℝ) / 3)) ^ (m.factorization p) := by
    intro p hp
    have hpPr := Nat.prime_of_mem_primeFactors hp
    generalize m.factorization p = e
    have hcube : ((e + 1 : ℕ) : ℝ) ^ 3 ≤
        ((if p < 8 then (2 : ℝ) else 1) * ((p : ℝ) ^ ((1 : ℝ) / 3)) ^ e) ^ 3 := by
      rw [mul_pow, ← pow_mul, mul_comm e 3, pow_mul]
      have hp3 : ((p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (p : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]; norm_num
      rw [hp3]
      by_cases hlt : p < 8
      · simp only [hlt, ite_true]
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpPr.two_le
        have h8 : ((e + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * (2 : ℝ) ^ e := by
          exact_mod_cast cube_succ_le_eight_mul_two_pow e
        have hpow : (2 : ℝ) ^ e ≤ (p : ℝ) ^ e := pow_le_pow_left₀ (by norm_num) hp2 e
        nlinarith [h8, hpow]
      · simp only [hlt, ite_false, one_pow, one_mul]
        have hp8 : (8 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 8 ≤ p by omega)
        have hnat : (e + 1) ^ 3 ≤ 8 ^ e := by
          rcases eq_or_ne e 0 with rfl | he0
          · norm_num
          · rcases eq_or_ne e 1 with rfl | he1
            · norm_num
            · have h1 := cube_succ_le_eight_mul_two_pow e
              have h2 : 8 * 2 ^ e ≤ 8 ^ e := by
                have h2a : 8 * 2 ^ e = 2 ^ (e + 3) := by
                  rw [pow_add]; norm_num; ring
                have h3 : 8 ^ e = 2 ^ (3 * e) := by
                  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
                rw [h2a, h3]
                exact Nat.pow_le_pow_right (by norm_num) (by omega)
              exact h1.trans h2
        have h8 : ((e + 1 : ℕ) : ℝ) ^ 3 ≤ (8 : ℝ) ^ e := by exact_mod_cast hnat
        exact h8.trans (pow_le_pow_left₀ (by norm_num) hp8 e)
    have hrhs_nn : 0 ≤ (if p < 8 then (2 : ℝ) else 1) * ((p : ℝ) ^ ((1 : ℝ) / 3)) ^ e := by
      split_ifs <;> positivity
    by_contra! hgt
    have hgt3 : ((if p < 8 then (2 : ℝ) else 1) * ((p : ℝ) ^ ((1 : ℝ) / 3)) ^ e) ^ 3 <
        ((e + 1 : ℕ) : ℝ) ^ 3 := pow_lt_pow_left₀ hgt hrhs_nn (by norm_num)
    linarith
  have hSub4 : m.primeFactors.filter (fun p => p < 8) ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpf, hlt⟩ := Finset.mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hp2 := hpr.two_le
    interval_cases p
    · simp
    · simp
    · norm_num at hpr
    · simp
    · norm_num at hpr
    · simp
  have hFactor2 : (∏ p ∈ m.primeFactors, (if p < 8 then (2 : ℝ) else 1)) ≤ 16 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hcardLe : (m.primeFactors.filter (fun p => p < 8)).card ≤ 4 := by
      have := Finset.card_le_card hSub4
      simpa using this
    calc
      (2 : ℝ) ^ (m.primeFactors.filter (fun p => p < 8)).card ≤ (2 : ℝ) ^ 4 :=
        pow_le_pow_right₀ (by norm_num) hcardLe
      _ = 16 := by norm_num
  calc
    (m.divisors.card : ℝ)
        = ∏ p ∈ m.primeFactors, ((m.factorization p + 1 : ℕ) : ℝ) := by
          rw [hCard]; push_cast; rfl
    _ ≤ ∏ p ∈ m.primeFactors,
          ((if p < 8 then (2 : ℝ) else 1) * ((p : ℝ) ^ ((1 : ℝ) / 3)) ^ (m.factorization p)) :=
      finset_prod_le_prod_nn _ _ _ (fun _ _ => Nat.cast_nonneg _) hPrime
    _ = (∏ p ∈ m.primeFactors, (if p < 8 then (2 : ℝ) else 1)) * (m : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [Finset.prod_mul_distrib, hRpow]
    _ ≤ 16 * (m : ℝ) ^ ((1 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right hFactor2 (Real.rpow_nonneg (Nat.cast_nonneg m) _)


private lemma totient_inv_eq_prod_primeFactors {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / (Nat.totient n : ℝ) =
      ((1 : ℝ) / (n : ℝ)) * (∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hTot : (Nat.totient n : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
    have hQ : (Nat.totient n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - ((p : ℚ))⁻¹) :=
      Nat.totient_eq_mul_prod_factors n
    have hR := congrArg (fun r : ℚ => (r : ℝ)) hQ
    push_cast at hR
    simpa only [one_div] using hR
  have hProdPos : 0 < ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  rw [hTot]
  field_simp [hnPos.ne', hProdPos.ne']



lemma inv_totient_le_mertens_log :
    ∃ C_M : ℝ, 0 < C_M ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ (N q : ℕ), N₀ ≤ N → 1 ≤ q → q ≤ N →
        (1 : ℝ) / (Nat.totient q : ℝ) ≤ C_M * Real.log (N : ℝ) / (q : ℝ) := by
  obtain ⟨_M, γ, C, hCpos, _, hMert⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  have hLogTend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hExpPos : 0 < Real.exp (-γ) := Real.exp_pos _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (3 : ℕ)).and
      (hLogTend.eventually_ge_atTop (max 2 (2 * C / Real.exp (-γ)))))
  refine ⟨2 * Real.exp γ, by positivity, max 3 N₀, le_max_left _ _, ?_⟩
  intro N q hN hq1 hqN
  obtain ⟨hN3, hLogBig⟩ := hN₀ N ((le_max_right 3 N₀).trans hN)
  have hLogPos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hLogBig)
  have hM3 : |∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ)) -
      Real.exp (-γ) / Real.log (N : ℝ)| ≤ C / (Real.log (N : ℝ)) ^ 2 := by
    convert (hMert N hN3).2.2 using 2
    congr 1; exact Finset.prod_congr (by ext p; simp) (fun _ _ => rfl)
  have hLow : Real.exp (-γ) / (2 * Real.log (N : ℝ)) ≤
      ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ)) := by
    have hDiff := (abs_sub_le_iff.mp hM3).2
    have hErr : C / (Real.log (N : ℝ)) ^ 2 ≤ Real.exp (-γ) / (2 * Real.log (N : ℝ)) := by
      have hge : 2 * C / Real.exp (-γ) ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hLogBig
      have hmul : 2 * C ≤ Real.log (N : ℝ) * Real.exp (-γ) := (div_le_iff₀ hExpPos).mp hge
      rw [div_le_div_iff₀ (sq_pos_of_pos hLogPos) (by positivity)]
      nlinarith [hLogPos, hmul]
    have hHalf : Real.exp (-γ) / Real.log (N : ℝ) - Real.exp (-γ) / (2 * Real.log (N : ℝ)) =
        Real.exp (-γ) / (2 * Real.log (N : ℝ)) := by ring
    linarith
  have hSub : q.primeFactors ⊆ (Finset.Icc 2 N).filter Nat.Prime := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hple : p ≤ q := Nat.le_of_dvd (by omega) hdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hple.trans hqN⟩, hpr⟩
  have hProdGe : ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ)) ≤
      ∏ p ∈ q.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
    have hSplit := Finset.prod_sdiff (f := fun p : ℕ => 1 - (1 : ℝ) / (p : ℝ)) hSub
    rw [← hSplit]
    have hLe1 : ∏ p ∈ ((Finset.Icc 2 N).filter Nat.Prime) \ q.primeFactors,
        (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 := by
      refine finset_prod_le_one _ _ (fun p hp => ?_) (fun p _ => ?_)
      · have hpr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        have : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith
      · have : (0 : ℝ) ≤ (1 : ℝ) / (p : ℝ) := by positivity
        linarith
    have hNonneg : 0 ≤ ∏ p ∈ q.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    nlinarith [hLe1, hNonneg]
  have hQlow : Real.exp (-γ) / (2 * Real.log (N : ℝ)) ≤
      ∏ p ∈ q.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := hLow.trans hProdGe
  rw [totient_inv_eq_prod_primeFactors hq1]
  have hInv : (∏ p ∈ q.primeFactors, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ ≤
      2 * Real.exp γ * Real.log (N : ℝ) := by
    have h1 := inv_anti₀ (by positivity : 0 < Real.exp (-γ) / (2 * Real.log (N : ℝ))) hQlow
    have hEq : (Real.exp (-γ) / (2 * Real.log (N : ℝ)))⁻¹ = 2 * Real.exp γ * Real.log (N : ℝ) := by
      rw [inv_div, Real.exp_neg, div_inv_eq_mul]; ring
    linarith [h1, hEq]
  calc
    (1 : ℝ) / (q : ℝ) * (∏ p ∈ q.primeFactors, (1 - (1 : ℝ) / (p : ℝ)))⁻¹
        ≤ (1 : ℝ) / (q : ℝ) * (2 * Real.exp γ * Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = 2 * Real.exp γ * Real.log (N : ℝ) / (q : ℝ) := by ring


lemma card_ap_Icc_le (M q : ℕ) (a : ℤ) (hq : 1 ≤ q) :
    (((Finset.Icc 1 M).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))).card : ℝ) ≤
      (M : ℝ) / (q : ℝ) + 2 := by
  let r : ℕ := Int.toNat (a % (q : ℤ))
  have hrEq : (r : ℤ) = a % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))
  have hSub : (Finset.Icc 1 M).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))) ⊆
      (Finset.Icc 0 (M / q)).image (fun k => k * q + r) := by
    intro n hn
    obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
    obtain ⟨_, hnM⟩ := Finset.mem_Icc.mp hnI
    have hmod : (n : ℤ) % (q : ℤ) = (r : ℤ) := by
      rw [hrEq]
      have h1 : ((n : ℤ) - a) % (q : ℤ) = 0 := Int.emod_eq_zero_of_dvd hdvd
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h1
    have hmodN : n % q = r := by
      have : ((n % q : ℕ) : ℤ) = (r : ℤ) := by rw [Int.natCast_emod]; exact hmod
      exact_mod_cast this
    refine Finset.mem_image.mpr ⟨n / q, Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right hnM⟩, ?_⟩
    have hdm := Nat.div_add_mod n q
    have hcomm : q * (n / q) = (n / q) * q := mul_comm q (n / q)
    omega
  have hCard : ((Finset.Icc 1 M).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))).card ≤ M / q + 1 := by
    calc
      _ ≤ ((Finset.Icc 0 (M / q)).image (fun k => k * q + r)).card := Finset.card_le_card hSub
      _ ≤ (Finset.Icc 0 (M / q)).card := Finset.card_image_le
      _ = M / q + 1 := by simp [Nat.card_Icc]
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hDiv : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀ hqR]
    exact_mod_cast Nat.div_mul_le_self M q
  have hCardR : (((Finset.Icc 1 M).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))).card : ℝ) ≤
      ((M / q : ℕ) : ℝ) + 1 := by exact_mod_cast hCard
  linarith


private lemma abs_psiDisc_trivial_le (a : ℤ) {x : ℝ} (hx : 3 ≤ x) {q : ℕ} (hq : 1 ≤ q) :
    |psiDisc a x q| ≤ 2 * x * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hVonLe : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ArithmeticFunction.vonMangoldt n ≤ Real.log x := by
    intro n hn
    have hnLe : (n : ℝ) ≤ x := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hx0.le)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    exact (ArithmeticFunction.vonMangoldt_le_log).trans (Real.log_le_log (by linarith) hnLe)
  have hSumLe : ∀ (P : ℕ → Prop) [DecidablePred P],
      0 ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter P, ArithmeticFunction.vonMangoldt n ∧
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter P, ArithmeticFunction.vonMangoldt n) ≤ x * Real.log x := by
    intro P _
    refine ⟨Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg, ?_⟩
    calc
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter P, ArithmeticFunction.vonMangoldt n)
          ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log x := Finset.sum_le_sum hVonLe
      _ = (⌊x⌋₊ : ℝ) * Real.log x := by simp [Nat.card_Icc]
      _ ≤ x * Real.log x := mul_le_mul_of_nonneg_right (Nat.floor_le hx0.le) hlog0
  have h1 := hSumLe (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))
  have h2 := hSumLe (fun n : ℕ => Nat.Coprime n q)
  have hphi1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hdiv : (1 / (Nat.totient q : ℝ)) *
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
        ArithmeticFunction.vonMangoldt n) ≤ x * Real.log x := by
    have hinv : 1 / (Nat.totient q : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hphi1
    calc
      (1 / (Nat.totient q : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
            ArithmeticFunction.vonMangoldt n)
          ≤ 1 * (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
            ArithmeticFunction.vonMangoldt n) :=
        mul_le_mul_of_nonneg_right hinv h2.1
      _ ≤ x * Real.log x := by simpa using h2.2
  have hdiv0 : 0 ≤ (1 / (Nat.totient q : ℝ)) *
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
        ArithmeticFunction.vonMangoldt n) := by positivity
  dsimp [psiDisc]
  rw [abs_le]
  have h1lo := h1.1
  have h1hi := h1.2
  constructor <;> linarith




theorem cor12_of_thm11 (h11 : Theorem11PsiHyp) : Part1Statement := by
  intro a ha δ η A hδ0 hδ42 hη0 hGap hA0
  let ε : ℝ := η / 250
  have hεPos : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C₁, hC₁pos, hThm⟩ := h11 a ha ε (A + 1) hεPos (by linarith)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (show (0 : ℝ) < η / 10 by positivity)).eventually_gt_atTop ((2 : ℝ) ^ 20)).and
      (eventually_ge_atTop (16 : ℝ)))
  let X₀ : ℝ := max 16 x₀
  have hX₀ge : 16 ≤ X₀ := le_max_left _ _
  let C_small : ℝ := 2 * X₀ ^ 2 * (Real.log X₀) ^ (A + 1)
  refine ⟨max (3 * C₁) C_small, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro x hx3
  dsimp only
  let D₁ : ℝ := x ^ (2 * δ + η / 2)
  let D₂ : ℝ := min (x ^ ((1 : ℝ) / 10 - 7 * δ / 5 - η)) (x ^ ((1 : ℝ) / 2 - 19 * δ - η))
  let Qset := (Finset.Icc 1 ⌊x ^ (((1 : ℝ) / 2) + δ)⌋₊).filter
    (fun q : ℕ => Nat.Coprime q a.natAbs ∧ ∃ d ∈ q.divisors, D₁ ≤ (d : ℝ) ∧ (d : ℝ) ≤ D₂)
  change (∑ q ∈ Qset, |psiDisc a x q|) ≤ max (3 * C₁) C_small * x / (Real.log x) ^ A
  have hxPos : 0 < x := by linarith
  have hlogXpos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hxBig : X₀ ≤ x
  · have ⟨hPowBig, hx16⟩ := hx₀ x ((le_max_right 16 x₀).trans hxBig)
    let Jmax : ℕ := Nat.log 2 ⌊x⌋₊
    let GoodJ : Finset ℕ := (Finset.Icc 0 Jmax).filter
      (fun j => D₁ / 2 < ((2 : ℝ) ^ j) ∧ ((2 : ℝ) ^ j) ≤ D₂)
    have hQsumLe : (∑ q ∈ Qset, |psiDisc a x q|) ≤
        ∑ j ∈ GoodJ,
          ∑ q₁ ∈ (Finset.Icc 1 ⌊2 * (2 : ℝ) ^ j⌋₊).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 2 + δ) / (2 : ℝ) ^ j⌋₊).filter
                (fun q₂ => Nat.Coprime q₂ a.natAbs),
              |psiDisc a x (q₁ * q₂)| := by
      let S_big : Finset (ℕ × ℕ × ℕ) :=
        GoodJ.biUnion fun j =>
          ((Finset.Icc 1 ⌊2 * (2 : ℝ) ^ j⌋₊).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)).biUnion fun q₁ =>
            ((Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 2 + δ) / (2 : ℝ) ^ j⌋₊).filter
              (fun q₂ => Nat.Coprime q₂ a.natAbs)).image fun q₂ => (j, q₁, q₂)
      have hWitness : ∀ q ∈ Qset, ∃ t ∈ S_big, t.2.1 * t.2.2 = q := by
        intro q hq
        obtain ⟨hqI, hcop, d, hdDiv, hdLo, hdHi⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq1, hqLe⟩ := Finset.mem_Icc.mp hqI
        obtain ⟨hdDvd, _hq0⟩ := Nat.mem_divisors.mp hdDiv
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdDvd (by omega)
        let j : ℕ := Nat.log 2 d
        have h2jLe : (2 : ℝ) ^ j ≤ (d : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hdLt : (d : ℝ) < (2 : ℝ) ^ (j + 1) := by
          exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) d
        have h2jGt : D₁ / 2 < (2 : ℝ) ^ j := by
          rw [pow_succ] at hdLt; linarith
        have hD2LeX : D₂ ≤ x := by
          have h1 : x ^ ((1 : ℝ) / 10 - 7 * δ / 5 - η) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          rw [Real.rpow_one] at h1
          exact (min_le_left _ _).trans h1
        have hdLeX : d ≤ ⌊x⌋₊ := Nat.le_floor (hdHi.trans hD2LeX)
        have hjLe : j ≤ Jmax := Nat.log_mono_right hdLeX
        have hjMem : j ∈ GoodJ := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hjLe⟩, h2jGt, h2jLe.trans hdHi⟩
        let q₂ : ℕ := q / d
        have hmul : d * q₂ = q := Nat.mul_div_cancel' hdDvd
        have hq2Pos : 1 ≤ q₂ := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; omega
        have hqR : (q : ℝ) ≤ x ^ ((1 : ℝ) / 2 + δ) :=
          (Nat.cast_le.mpr hqLe).trans (Nat.floor_le (by positivity))
        have hq2Le : (q₂ : ℝ) ≤ x ^ ((1 : ℝ) / 2 + δ) / (2 : ℝ) ^ j := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : (q₂ : ℝ) * (2 : ℝ) ^ j ≤ (q₂ : ℝ) * (d : ℝ) :=
            mul_le_mul_of_nonneg_left h2jLe (Nat.cast_nonneg _)
          have h2 : (q₂ : ℝ) * (d : ℝ) = (q : ℝ) := by
            rw [mul_comm]; exact_mod_cast hmul
          linarith
        have hcop1 : Nat.Coprime d a.natAbs := hcop.coprime_dvd_left hdDvd
        have hcop2 : Nat.Coprime q₂ a.natAbs := hcop.coprime_dvd_left ⟨d, by rw [mul_comm]; exact hmul.symm⟩
        have htMem : (j, d, q₂) ∈ S_big := by
          refine Finset.mem_biUnion.mpr ⟨j, hjMem, ?_⟩
          refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor (by rw [pow_succ] at hdLt; linarith)⟩, hcop1⟩, ?_⟩
          refine Finset.mem_image.mpr ⟨q₂, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hq2Pos, Nat.le_floor hq2Le⟩, hcop2⟩, rfl⟩
        exact ⟨(j, d, q₂), htMem, hmul⟩
      choose f hfMem hfMul using hWitness
      have hInj : ∀ (q₁ : ℕ) (hq₁ : q₁ ∈ Qset) (q₂ : ℕ) (hq₂ : q₂ ∈ Qset),
          f q₁ hq₁ = f q₂ hq₂ → q₁ = q₂ := by
        intro q₁ hq₁ q₂ hq₂ heq
        have h1 := hfMul q₁ hq₁
        have h2 := hfMul q₂ hq₂
        rw [heq] at h1
        exact h1.symm.trans h2
      have hSubImg : Qset.attach.image (fun x => f x.1 x.2) ⊆ S_big := by
        intro t ht
        obtain ⟨⟨q, hq⟩, _, rfl⟩ := Finset.mem_image.mp ht
        exact hfMem q hq
      have hSumSbig : (∑ t ∈ S_big, |psiDisc a x (t.2.1 * t.2.2)|) =
          ∑ j ∈ GoodJ,
            ∑ q₁ ∈ (Finset.Icc 1 ⌊2 * (2 : ℝ) ^ j⌋₊).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ q₂ ∈ (Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 2 + δ) / (2 : ℝ) ^ j⌋₊).filter
                  (fun q₂ => Nat.Coprime q₂ a.natAbs),
                |psiDisc a x (q₁ * q₂)| := by
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun q₁ _ => ?_
            rw [Finset.sum_image]
            intro a₁ _ a₂ _ h; exact (Prod.mk.inj (Prod.mk.inj h).2).2
          · intro a₁ _ a₂ _ hne
            exact Finset.disjoint_left.mpr fun t ht1 ht2 => by
              obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ht1
              obtain ⟨_, _, h2⟩ := Finset.mem_image.mp ht2
              exact hne (Prod.mk.inj (Prod.mk.inj h2).2).1.symm
        · intro j₁ _ j₂ _ hne
          exact Finset.disjoint_left.mpr fun t ht1 ht2 => by
            obtain ⟨_, _, ht1'⟩ := Finset.mem_biUnion.mp ht1
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ht1'
            obtain ⟨_, _, ht2'⟩ := Finset.mem_biUnion.mp ht2
            obtain ⟨_, _, h2⟩ := Finset.mem_image.mp ht2'
            exact hne (Prod.mk.inj h2).1.symm
      rw [← hSumSbig]
      calc
        (∑ q ∈ Qset, |psiDisc a x q|)
            = ∑ q ∈ Qset.attach, |psiDisc a x ((f q.1 q.2).2.1 * (f q.1 q.2).2.2)| := by
              rw [← Finset.sum_attach Qset (fun q => |psiDisc a x q|)]
              refine Finset.sum_congr rfl fun ⟨q, hq⟩ _ => by rw [hfMul q hq]
        _ = ∑ t ∈ Qset.attach.image (fun x => f x.1 x.2), |psiDisc a x (t.2.1 * t.2.2)| := by
              rw [Finset.sum_image (f := fun t : ℕ × ℕ × ℕ => |psiDisc a x (t.2.1 * t.2.2)|)]
              rintro ⟨q₁, hq₁⟩ _ ⟨q₂, hq₂⟩ _ heq
              exact Subtype.ext (hInj q₁ hq₁ q₂ hq₂ heq)
        _ ≤ ∑ t ∈ S_big, |psiDisc a x (t.2.1 * t.2.2)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hSubImg (fun _ _ _ => abs_nonneg _)
    have hEachJ : ∀ j ∈ GoodJ,
        (∑ q₁ ∈ (Finset.Icc 1 ⌊2 * (2 : ℝ) ^ j⌋₊).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 2 + δ) / (2 : ℝ) ^ j⌋₊).filter
              (fun q₂ => Nat.Coprime q₂ a.natAbs),
            |psiDisc a x (q₁ * q₂)|) ≤
        C₁ * x / (Real.log x) ^ (A + 1) := by
      intro j hj
      obtain ⟨_, hDgt, hDle⟩ := Finset.mem_filter.mp hj
      let D : ℝ := (2 : ℝ) ^ j
      let Q₁ : ℝ := 2 * D
      let Q₂ : ℝ := x ^ ((1 : ℝ) / 2 + δ) / D
      have hDpos : 0 < D := by positivity
      have hDge1 : 1 ≤ D := one_le_pow₀ (by norm_num)
      have hQ1ge1 : 1 ≤ Q₁ := by dsimp [Q₁]; linarith
      have hDleX10 : D ≤ x ^ ((1 : ℝ) / 10 - 7 * δ / 5 - η) := hDle.trans (min_le_left _ _)
      have hDleX19 : D ≤ x ^ ((1 : ℝ) / 2 - 19 * δ - η) := hDle.trans (min_le_right _ _)
      have hQ2ge1 : 1 ≤ Q₂ := by
        dsimp [Q₂]
        rw [one_le_div hDpos]
        exact hDleX10.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      have hC1 : Q₁ * Q₂ ^ 2 < x ^ (1 - 100 * ε) := by
        have hEq : Q₁ * Q₂ ^ 2 = 2 * x ^ (1 + 2 * δ) / D := by
          dsimp [Q₁, Q₂]
          have hsq : (x ^ ((1 : ℝ) / 2 + δ)) ^ 2 = x ^ (1 + 2 * δ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; congr 1; push_cast; ring
          rw [div_pow, hsq]
          field_simp [hDpos.ne']
        rw [hEq, div_lt_iff₀ hDpos]
        have h4 : (4 : ℝ) < x ^ (η / 10) := lt_trans (by norm_num) hPowBig
        have hExp : x ^ (1 - 100 * ε) * (D₁ / 2) = (1 / 2) * x ^ (1 + 2 * δ + η / 10) := by
          dsimp [D₁, ε]
          rw [mul_div_assoc', ← Real.rpow_add hxPos]
          ring_nf
        have hMul : 2 * x ^ (1 + 2 * δ) < (1 / 2) * x ^ (1 + 2 * δ + η / 10) := by
          have hsplit : x ^ (1 + 2 * δ + η / 10) = x ^ (1 + 2 * δ) * x ^ (η / 10) := by
            rw [← Real.rpow_add hxPos]
          rw [hsplit]
          have hxp : 0 < x ^ (1 + 2 * δ) := Real.rpow_pos_of_pos hxPos _
          nlinarith [h4, hxp]
        have hStep : x ^ (1 - 100 * ε) * (D₁ / 2) < x ^ (1 - 100 * ε) * D :=
          mul_lt_mul_of_pos_left hDgt (Real.rpow_pos_of_pos hxPos _)
        linarith [hExp, hMul, hStep]
      have hC2 : Q₁ ^ 12 * Q₂ ^ 7 < x ^ (4 - 100 * ε) := by
        have hEq : Q₁ ^ 12 * Q₂ ^ 7 = (2 : ℝ) ^ 12 * D ^ 5 * x ^ ((7 : ℝ) / 2 + 7 * δ) := by
          dsimp [Q₁, Q₂]
          have h7 : (x ^ ((1 : ℝ) / 2 + δ)) ^ 7 = x ^ ((7 : ℝ) / 2 + 7 * δ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; congr 1; push_cast; ring
          rw [mul_pow, div_pow, h7]
          field_simp [hDpos.ne']
        rw [hEq]
        have hD5 : D ^ 5 ≤ x ^ ((1 : ℝ) / 2 - 7 * δ - 5 * η) := by
          calc
            D ^ 5 ≤ (x ^ ((1 : ℝ) / 10 - 7 * δ / 5 - η)) ^ 5 :=
              pow_le_pow_left₀ hDpos.le hDleX10 5
            _ = x ^ ((1 : ℝ) / 2 - 7 * δ - 5 * η) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; congr 1; push_cast; ring
        have hProd : D ^ 5 * x ^ ((7 : ℝ) / 2 + 7 * δ) ≤ x ^ (4 - 5 * η) := by
          calc
            D ^ 5 * x ^ ((7 : ℝ) / 2 + 7 * δ)
                ≤ x ^ ((1 : ℝ) / 2 - 7 * δ - 5 * η) * x ^ ((7 : ℝ) / 2 + 7 * δ) :=
              mul_le_mul_of_nonneg_right hD5 (Real.rpow_nonneg hxPos.le _)
            _ = x ^ (4 - 5 * η) := by rw [← Real.rpow_add hxPos]; congr 1; ring
        have hSplit : x ^ (4 - 100 * ε) = x ^ (4 - 5 * η) * x ^ ((23 : ℝ) / 5 * η) := by
          dsimp [ε]; rw [← Real.rpow_add hxPos]; congr 1; ring
        have h212 : (2 : ℝ) ^ 12 < x ^ ((23 : ℝ) / 5 * η) :=
          lt_of_lt_of_le (lt_trans (by norm_num) hPowBig)
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
        rw [hSplit]
        have hpos : 0 < x ^ (4 - 5 * η) := Real.rpow_pos_of_pos hxPos _
        nlinarith [hProd, h212, hpos]
      have hC3 : Q₁ ^ 20 * Q₂ ^ 19 < x ^ (10 - 100 * ε) := by
        have hEq : Q₁ ^ 20 * Q₂ ^ 19 = (2 : ℝ) ^ 20 * D * x ^ ((19 : ℝ) / 2 + 19 * δ) := by
          dsimp [Q₁, Q₂]
          have h19 : (x ^ ((1 : ℝ) / 2 + δ)) ^ 19 = x ^ ((19 : ℝ) / 2 + 19 * δ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]; congr 1; push_cast; ring
          rw [mul_pow, div_pow, h19]
          field_simp [hDpos.ne']
        rw [hEq]
        have hProd : D * x ^ ((19 : ℝ) / 2 + 19 * δ) ≤ x ^ (10 - η) := by
          calc
            D * x ^ ((19 : ℝ) / 2 + 19 * δ)
                ≤ x ^ ((1 : ℝ) / 2 - 19 * δ - η) * x ^ ((19 : ℝ) / 2 + 19 * δ) :=
              mul_le_mul_of_nonneg_right hDleX19 (Real.rpow_nonneg hxPos.le _)
            _ = x ^ (10 - η) := by rw [← Real.rpow_add hxPos]; congr 1; ring
        have hSplit : x ^ (10 - 100 * ε) = x ^ (10 - η) * x ^ ((3 : ℝ) / 5 * η) := by
          dsimp [ε]; rw [← Real.rpow_add hxPos]; congr 1; ring
        have h220 : (2 : ℝ) ^ 20 < x ^ ((3 : ℝ) / 5 * η) :=
          lt_of_lt_of_le hPowBig (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
        rw [hSplit]
        have hpos : 0 < x ^ (10 - η) := Real.rpow_pos_of_pos hxPos _
        nlinarith [hProd, h220, hpos]
      exact hThm x Q₁ Q₂ hx3 ⟨hQ1ge1, hQ2ge1, hC1, hC2, hC3⟩
    have hGoodCard : (GoodJ.card : ℝ) ≤ 3 * Real.log x := by
      have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hc1 : GoodJ.card ≤ Jmax + 1 := by
        have hsub : GoodJ ⊆ Finset.Icc 0 Jmax := Finset.filter_subset _ _
        have := Finset.card_le_card hsub
        simpa [Nat.card_Icc] using this
      have hJle : (Jmax : ℝ) ≤ Real.log x / Real.log 2 := by
        rw [le_div_iff₀ hLog2Pos]
        have h2pow : ((2 ^ Jmax : ℕ) : ℝ) ≤ x :=
          (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (Nat.floor_pos.mpr (by linarith)).ne')).trans
            (Nat.floor_le hxPos.le)
        have hlog := Real.log_le_log (by positivity) h2pow
        rw [Nat.cast_pow, Real.log_pow] at hlog
        exact hlog
      have hLog2 : (69 : ℝ) / 100 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hLogX2 : (2 : ℝ) < Real.log x := by
        have h16 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx16
        have h16eq : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
        linarith
      have hcR : (GoodJ.card : ℝ) ≤ (Jmax : ℝ) + 1 := by exact_mod_cast hc1
      have hdiv : Real.log x / Real.log 2 ≤ 2 * Real.log x := by
        rw [div_le_iff₀ hLog2Pos]; nlinarith [hLog2, hlogXpos]
      linarith
    calc
      (∑ q ∈ Qset, |psiDisc a x q|)
          ≤ ∑ _j ∈ GoodJ, (C₁ * x / (Real.log x) ^ (A + 1)) :=
        hQsumLe.trans (Finset.sum_le_sum hEachJ)
      _ = (GoodJ.card : ℝ) * (C₁ * x / (Real.log x) ^ (A + 1)) := by simp
      _ ≤ (3 * Real.log x) * (C₁ * x / (Real.log x) ^ (A + 1)) :=
        mul_le_mul_of_nonneg_right hGoodCard (by positivity)
      _ = 3 * C₁ * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogXpos, Real.rpow_one]
        field_simp [hlogXpos.ne', (Real.rpow_pos_of_pos hlogXpos A).ne']
      _ ≤ max (3 * C₁) C_small * x / (Real.log x) ^ A := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le
  · have hxLt : x < X₀ := lt_of_not_ge hxBig
    have hCardQ : (Qset.card : ℝ) ≤ X₀ := by
      have h1 : Qset.card ≤ ⌊x ^ ((1 : ℝ) / 2 + δ)⌋₊ := by
        have hsub : Qset ⊆ Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 2 + δ)⌋₊ := Finset.filter_subset _ _
        have := Finset.card_le_card hsub
        simpa [Nat.card_Icc] using this
      have h2 : (⌊x ^ ((1 : ℝ) / 2 + δ)⌋₊ : ℝ) ≤ x ^ ((1 : ℝ) / 2 + δ) :=
        Nat.floor_le (by positivity)
      have h3 : x ^ ((1 : ℝ) / 2 + δ) ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rw [Real.rpow_one] at h3
      have h1R : (Qset.card : ℝ) ≤ (⌊x ^ ((1 : ℝ) / 2 + δ)⌋₊ : ℝ) := by exact_mod_cast h1
      linarith
    have hSumTriv : (∑ q ∈ Qset, |psiDisc a x q|) ≤ X₀ * (2 * x * Real.log x) := by
      calc
        (∑ q ∈ Qset, |psiDisc a x q|)
            ≤ ∑ _q ∈ Qset, (2 * x * Real.log x) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
          exact abs_psiDisc_trivial_le a hx3 hq1
        _ = (Qset.card : ℝ) * (2 * x * Real.log x) := by simp
        _ ≤ X₀ * (2 * x * Real.log x) :=
          mul_le_mul_of_nonneg_right hCardQ (by positivity)
    have hLogLe : Real.log x ≤ Real.log X₀ := Real.log_le_log hxPos hxLt.le
    have hLogPow : (Real.log x) ^ (A + 1) ≤ (Real.log X₀) ^ (A + 1) :=
      Real.rpow_le_rpow hlogXpos.le hLogLe (by linarith)
    have hSmall : X₀ * (2 * x * Real.log x) ≤ C_small * x / (Real.log x) ^ A := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogXpos A)]
      have hMul : X₀ * (2 * x * Real.log x) * (Real.log x) ^ A =
          2 * X₀ * x * (Real.log x) ^ (A + 1) := by
        rw [Real.rpow_add hlogXpos, Real.rpow_one]; ring
      rw [hMul]
      dsimp [C_small]
      have hXsq : X₀ ≤ X₀ ^ 2 := by nlinarith
      calc
        2 * X₀ * x * (Real.log x) ^ (A + 1)
            = X₀ * (2 * x * (Real.log x) ^ (A + 1)) := by ring
        _ ≤ X₀ ^ 2 * (2 * x * (Real.log x) ^ (A + 1)) :=
          mul_le_mul_of_nonneg_right hXsq (by positivity)
        _ = (2 * X₀ ^ 2 * x) * (Real.log x) ^ (A + 1) := by ring
        _ ≤ (2 * X₀ ^ 2 * x) * (Real.log X₀) ^ (A + 1) :=
          mul_le_mul_of_nonneg_left hLogPow (by positivity)
        _ = 2 * X₀ ^ 2 * (Real.log X₀) ^ (A + 1) * x := by ring
    exact hSumTriv.trans (hSmall.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hxPos.le) (by positivity)))

end

end Conjectures.Goldbach.Maynard11over21
