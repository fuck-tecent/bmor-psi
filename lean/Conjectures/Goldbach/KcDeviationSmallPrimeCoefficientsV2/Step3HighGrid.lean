import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.Step3MajorGlobal
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.TranslatedGrid

/-!
# Step 3A-3: High-Denominator Translated Grid L2 Bound (`Jhigh_translated_grid_l2`)

Proves:
1. `sum_divisors_rpow_neg_half_le`: for `1 ≤ n`,
   `∑ g ∈ n.divisors, (g : ℝ)^(-(1/2 : ℝ)) ≤ (4 : ℝ) ^ 256 * (n : ℝ)^(1/64 : ℝ)`.
2. `Jhigh_translated_grid_l2`: for `3 ≤ H`, `1 ≤ Q0 ≤ arcQ H`, `1 ≤ k_step ≤ h_grid`,
   `H / 8 ≤ h_grid ≤ H`, and `β : ℝ`:
   `∑ j ∈ Finset.range k_step, ∫ t in -(1 / h_grid)..(1 / h_grid),
      ‖Jhigh H Q0 ((β + j / k_step + t : ℝ) : AddCircle 1)‖^2 ≤
    C_hi * H * ((Real.log (3 * H))^4 * (k_step : ℝ)^(1/64 : ℝ) / Real.sqrt (Q0 : ℝ) +
      (k_step : ℝ) * (Real.log (3 * H))^3 / H)`.
-/

namespace KcDeviationSpcV2

open scoped BigOperators
open Finset Complex Real MeasureTheory ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle AddCircle KcDeviation

noncomputable section

/-! ### 1. Elementary Series and Divisor Bounds -/

private lemma sum_Icc_inv_sq_le {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ∑ m ∈ Finset.Icc a b, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 / (a : ℝ) := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  by_cases hab : b < a
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; positivity
  · push Not at hab
    have htele : ∀ n : ℕ, a ≤ n →
        ∑ m ∈ Finset.Icc a n, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / ((a : ℝ) ^ 2) + 1 / (a : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hka : k < a
        · have heq : k + 1 = a := by omega
          rw [heq, Finset.Icc_self, Finset.sum_singleton]; linarith
        · push Not at hka
          have hsplit : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : k + 1 ∉ Finset.Icc a k := by simp
          rw [hsplit, Finset.sum_insert hnot]
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
            rw [div_sub_div _ _ hkpos.ne' hk1pos.ne', one_mul, mul_one,
              div_le_div_iff₀ (pow_pos hk1pos 2) (mul_pos hkpos hk1pos)]
            push_cast; nlinarith
          linarith [ih hka]
    have h1 := htele b hab
    have ha_sq : 1 / ((a : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      exact one_div_le_one_div_of_le haR (by nlinarith)
    have hb_nn : 0 ≤ 1 / (b : ℝ) := by positivity
    have h2a : (1 : ℝ) / (a : ℝ) + 1 / (a : ℝ) = 2 / (a : ℝ) := by ring
    linarith

private lemma sum_Icc_inv_le {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ) ≤ 1 + Real.log (Q : ℝ) := by
  induction Q with
  | zero => omega
  | succ Q ih =>
    by_cases hQ0 : Q = 0
    · subst hQ0; simp
    · have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero hQ0
      have hsplit : Finset.Icc 1 (Q + 1) = insert (Q + 1) (Finset.Icc 1 Q) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : Q + 1 ∉ Finset.Icc 1 Q := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
      have hQ1pos : (0 : ℝ) < ((Q + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((Q + 1 : ℕ) : ℝ) ≤ Real.log ((Q + 1 : ℕ) : ℝ) - Real.log (Q : ℝ) := by
        rw [← Real.log_div hQ1pos.ne' hQpos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hQpos hQ1pos)
        have h2 : Real.log ((Q : ℝ) / ((Q + 1 : ℕ) : ℝ)) = -Real.log (((Q + 1 : ℕ) : ℝ) / (Q : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        rw [h2] at h1
        have h3 : 1 - (Q : ℝ) / ((Q + 1 : ℕ) : ℝ) = 1 / ((Q + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hQ1pos.ne']; ring
        linarith
      linarith [ih hQ1]

private lemma divisors_rpow_neg_half_mul {a b : ℕ} (hcop : Nat.Coprime a b) :
    ∑ g ∈ (a * b).divisors, (g : ℝ) ^ (-(1 / 2 : ℝ)) =
      (∑ g1 ∈ a.divisors, (g1 : ℝ) ^ (-(1 / 2 : ℝ))) *
      (∑ g2 ∈ b.divisors, (g2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hbij : (a * b).divisors = (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    ext g
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨hdvd, _⟩
      refine ⟨Nat.gcd g a, Nat.gcd g b,
        ⟨⟨Nat.gcd_dvd_right g a, ha⟩, ⟨Nat.gcd_dvd_right g b, hb⟩⟩, ?_⟩
      have h2 : Nat.gcd g (a * b) = Nat.gcd g a * Nat.gcd g b := hcop.gcd_mul g
      rw [← h2, Nat.gcd_eq_left hdvd]
    · rintro ⟨g1, g2, ⟨⟨hd1, _⟩, ⟨hd2, _⟩⟩, rfl⟩
      exact ⟨mul_dvd_mul hd1 hd2, mul_ne_zero ha hb⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ((a.divisors ×ˢ b.divisors) : Set (ℕ × ℕ)) := by
    rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
    dsimp only at heq
    have h1' : x1 ∈ a.divisors ∧ y1 ∈ b.divisors := by simpa using h1
    have h2' : x2 ∈ a.divisors ∧ y2 ∈ b.divisors := by simpa using h2
    have hx1a : x1 ∣ a := (Nat.mem_divisors.mp h1'.1).1
    have hy1b : y1 ∣ b := (Nat.mem_divisors.mp h1'.2).1
    have hx2a : x2 ∣ a := (Nat.mem_divisors.mp h2'.1).1
    have hy2b : y2 ∣ b := (Nat.mem_divisors.mp h2'.2).1
    have hc12 : Nat.Coprime x1 y2 := hcop.coprime_dvd_left hx1a |>.coprime_dvd_right hy2b
    have hc21 : Nat.Coprime x2 y1 := hcop.coprime_dvd_left hx2a |>.coprime_dvd_right hy1b
    have hx1_dvd_x2 : x1 ∣ x2 := hc12.dvd_of_dvd_mul_right ⟨y1, heq.symm⟩
    have hx2_dvd_x1 : x2 ∣ x1 := hc21.dvd_of_dvd_mul_right ⟨y2, heq⟩
    have hx_eq : x1 = x2 := Nat.dvd_antisymm hx1_dvd_x2 hx2_dvd_x1
    have hx1_pos : 0 < x1 := Nat.pos_of_dvd_of_pos hx1a (Nat.pos_of_ne_zero ha)
    have hy_eq : y1 = y2 := Nat.eq_of_mul_eq_mul_left hx1_pos (hx_eq ▸ heq)
    exact Prod.ext hx_eq hy_eq
  rw [hbij, Finset.sum_image (fun p1 hp1 p2 hp2 h => hinj (by simpa using hp1) (by simpa using hp2) h),
    Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g2 _ => ?_
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

private lemma divisors_rpow_neg_half_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    ∑ g ∈ (p ^ e).divisors, (g : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (if p < 256 then (4 : ℝ) else 1) * (((p ^ e : ℕ) : ℝ) ^ (1 / 64 : ℝ)) := by
  have hdiv : (p ^ e).divisors = (Finset.range (e + 1)).image (fun j => p ^ j) := by
    ext g
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hdvd, _⟩
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Nat.pow_dvd_pow p (by omega), pow_ne_zero e hp.ne_zero⟩
  have hinj : ∀ j1 ∈ Finset.range (e + 1), ∀ j2 ∈ Finset.range (e + 1), p ^ j1 = p ^ j2 → j1 = j2 :=
    fun _ _ _ _ h => Nat.pow_right_injective hp.two_le h
  rw [hdiv, Finset.sum_image hinj]
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  set r : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ))
  have hr_eq : r = 1 / Real.sqrt (p : ℝ) := by
    dsimp only [r]
    rw [Real.rpow_neg hpR.le, ← Real.sqrt_eq_rpow, one_div]
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := by
    rw [hr_eq, div_lt_one (Real.sqrt_pos.mpr hpR)]
    have h1 : (1 : ℝ) < (p : ℝ) := by linarith
    simpa using Real.sqrt_lt_sqrt zero_le_one h1
  have hsum_geom : ∑ j ∈ Finset.range (e + 1), ((p ^ j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / (1 - r) := by
    have hterm (j : ℕ) : ((p ^ j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = r ^ j := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hpR.le, mul_comm,
        Real.rpow_mul hpR.le, Real.rpow_natCast]
    simp_rw [hterm]
    rw [geom_sum_eq hr_lt1.ne]
    have hnn : 0 ≤ r ^ (e + 1) := pow_nonneg hr_pos.le _
    have hden : 0 < 1 - r := sub_pos.mpr hr_lt1
    have hrew : (r ^ (e + 1) - 1) / (r - 1) = (1 - r ^ (e + 1)) / (1 - r) := by
      field_simp [hden.ne', (sub_ne_zero.mpr hr_lt1.ne)]; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  have hpe_ge_p : (p : ℝ) ≤ ((p ^ e : ℕ) : ℝ) := by
    have : p ≤ p ^ e := Nat.le_self_pow (by omega : e ≠ 0) p
    exact_mod_cast this
  have hpe_rpow_ge : (p : ℝ) ^ (1 / 64 : ℝ) ≤ ((p ^ e : ℕ) : ℝ) ^ (1 / 64 : ℝ) :=
    Real.rpow_le_rpow hpR.le hpe_ge_p (by norm_num)
  by_cases hlt : p < 256
  · rw [ite_eq_left hlt]
    have hsqrt2 : (4 / 3 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      have hsq : (4 / 3 : ℝ) ^ 2 ≤ (p : ℝ) := by nlinarith
      calc (4 / 3 : ℝ) = Real.sqrt ((4 / 3 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hsq
    have hr_le : r ≤ 3 / 4 := by
      rw [hr_eq, div_le_iff₀ (Real.sqrt_pos.mpr hpR)]; nlinarith
    have hinv_le : 1 / (1 - r) ≤ 4 := by
      rw [div_le_iff₀ (sub_pos.mpr hr_lt1)]; linarith
    have h1_le : (1 : ℝ) ≤ ((p ^ e : ℕ) : ℝ) ^ (1 / 64 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith
  · rw [ite_eq_right hlt, one_mul]
    push Not at hlt
    have hp256 : (256 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlt
    have hsqrt16 : (16 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      have hsq : (16 : ℝ) ^ 2 ≤ (p : ℝ) := by linarith
      calc (16 : ℝ) = Real.sqrt ((16 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hsq
    have hr_le : r ≤ 1 / 16 := by
      rw [hr_eq, div_le_iff₀ (Real.sqrt_pos.mpr hpR)]; nlinarith
    have hinv_le : 1 / (1 - r) ≤ 16 / 15 := by
      rw [div_le_iff₀ (sub_pos.mpr hr_lt1)]; linarith
    have h16_le : (16 / 15 : ℝ) ≤ (p : ℝ) ^ (1 / 64 : ℝ) := by
      have h8 : (16 / 15 : ℝ) ^ 8 ≤ 2 := by norm_num
      have h64 : (16 / 15 : ℝ) ^ (64 : ℕ) ≤ (p : ℝ) := by
        calc (16 / 15 : ℝ) ^ (64 : ℕ) = ((16 / 15 : ℝ) ^ 8) ^ 8 := by ring
          _ ≤ (2 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) h8 8
          _ = 256 := by norm_num
          _ ≤ (p : ℝ) := hp256
      have h1 := Real.rpow_le_rpow (by positivity) h64 (by norm_num : (0 : ℝ) ≤ 1 / 64)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      exact h1
    linarith

/-- For every `n ≥ 1`, `∑ g ∈ n.divisors, g^(-1/2) ≤ 4^256 * n^(1/64)`. -/
theorem sum_divisors_rpow_neg_half_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ g ∈ n.divisors, (g : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (4 : ℝ) ^ 256 * (n : ℝ) ^ (1 / 64 : ℝ) := by
  have hstrong : ∀ m : ℕ, 1 ≤ m →
      ∑ g ∈ m.divisors, (g : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        (4 : ℝ) ^ ((m.primeFactors.filter (fun p => p < 256)).card) * (m : ℝ) ^ (1 / 64 : ℝ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm1
      by_cases hm_eq1 : m = 1
      · subst hm_eq1; simp
      · have hm_gt1 : 1 < m := by omega
        set p := m.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hpm : p ∣ m := Nat.minFac_dvd m
        set e := m.factorization p
        have he_pos : 1 ≤ e := by
          have : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
          have hnz := (Nat.mem_primeFactors.mp this)
          exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [← Nat.support_factorization] at this))
        have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
        set q := m / (p ^ e)
        have hm_eq : m = p ^ e * q := (Nat.mul_div_cancel' hpe_dvd).symm
        have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 => by
          rw [hq0, mul_zero] at hm_eq; omega
        have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        have hq_lt : q < m := by
          have : 1 * q < p ^ e * q := Nat.mul_lt_mul_of_pos_right hpe_gt1 hq_pos
          omega
        have hnot_dvd_q : ¬ p ∣ q := by
          intro hpq
          have hpow_dvd : p ^ (e + 1) ∣ m := by
            rw [hm_eq, pow_succ]
            obtain ⟨r, hqr⟩ := hpq
            rw [hqr]; exact ⟨r, by ring⟩
          have hle := (hp.pow_dvd_iff_le_factorization (by omega : m ≠ 0)).mp hpow_dvd
          omega
        have hcop : Nat.Coprime (p ^ e) q := (hp.coprime_iff_not_dvd.mpr hnot_dvd_q).pow_left e
        have hmul_div := divisors_rpow_neg_half_mul hcop
        rw [← hm_eq] at hmul_div
        have hpf_m : m.primeFactors = insert p q.primeFactors := by
          ext r
          simp only [Nat.mem_primeFactors, Finset.mem_insert]
          constructor
          · rintro ⟨hr, hrm, _⟩
            rw [hm_eq] at hrm
            rcases hr.dvd_mul.mp hrm with h1 | h2
            · left; exact (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h1)
            · right; exact ⟨hr, h2, by omega⟩
          · rintro (rfl | ⟨hr, hrq, _⟩)
            · exact ⟨hp, hpm, by omega⟩
            · exact ⟨hr, dvd_trans hrq ⟨p ^ e, by rw [mul_comm]; exact hm_eq⟩, by omega⟩
        have hp_not_q : p ∉ q.primeFactors := fun h => hnot_dvd_q (Nat.mem_primeFactors.mp h).2.1
        have hih := ih q hq_lt hq_pos
        have hpp := divisors_rpow_neg_half_prime_pow hp he_pos
        have h1 := mul_le_mul hpp hih
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        rw [← hmul_div] at h1
        have hrpow_mul : (((p ^ e : ℕ) : ℝ) ^ (1 / 64 : ℝ)) * ((q : ℝ) ^ (1 / 64 : ℝ)) = (m : ℝ) ^ (1 / 64 : ℝ) := by
          rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul, ← hm_eq]
        by_cases hplt : p < 256
        · rw [ite_eq_left hplt] at h1
          have hfilt : m.primeFactors.filter (fun r => r < 256) =
              insert p (q.primeFactors.filter (fun r => r < 256)) := by
            rw [hpf_m, Finset.filter_insert, ite_eq_left hplt]
          have hp_not_f : p ∉ q.primeFactors.filter (fun r => r < 256) := fun h =>
            hp_not_q (Finset.mem_filter.mp h).1
          rw [hfilt, Finset.card_insert_of_notMem hp_not_f, pow_succ]
          calc ∑ g ∈ m.divisors, (g : ℝ) ^ (-(1 / 2 : ℝ))
              ≤ 4 * (((p ^ e : ℕ) : ℝ) ^ (1 / 64 : ℝ)) *
                  ((4 : ℝ) ^ (q.primeFactors.filter (fun r => r < 256)).card * (q : ℝ) ^ (1 / 64 : ℝ)) := h1
            _ = ((4 : ℝ) ^ (q.primeFactors.filter (fun r => r < 256)).card * 4) *
                  ((((p ^ e : ℕ) : ℝ) ^ (1 / 64 : ℝ)) * ((q : ℝ) ^ (1 / 64 : ℝ))) := by ring
            _ = ((4 : ℝ) ^ (q.primeFactors.filter (fun r => r < 256)).card * 4) * (m : ℝ) ^ (1 / 64 : ℝ) := by
                rw [hrpow_mul]
        · rw [ite_eq_right hplt, one_mul] at h1
          have hfilt : m.primeFactors.filter (fun r => r < 256) =
              q.primeFactors.filter (fun r => r < 256) := by
            rw [hpf_m, Finset.filter_insert, ite_eq_right hplt]
          rw [hfilt]
          calc ∑ g ∈ m.divisors, (g : ℝ) ^ (-(1 / 2 : ℝ))
              ≤ (((p ^ e : ℕ) : ℝ) ^ (1 / 64 : ℝ)) *
                  ((4 : ℝ) ^ (q.primeFactors.filter (fun r => r < 256)).card * (q : ℝ) ^ (1 / 64 : ℝ)) := h1
            _ = (4 : ℝ) ^ (q.primeFactors.filter (fun r => r < 256)).card *
                  ((((p ^ e : ℕ) : ℝ) ^ (1 / 64 : ℝ)) * ((q : ℝ) ^ (1 / 64 : ℝ))) := by ring
            _ = (4 : ℝ) ^ (q.primeFactors.filter (fun r => r < 256)).card * (m : ℝ) ^ (1 / 64 : ℝ) := by
                rw [hrpow_mul]
  have h1 := hstrong n hn
  have hcard : (n.primeFactors.filter (fun p => p < 256)).card ≤ 256 := by
    have hsub : n.primeFactors.filter (fun p => p < 256) ⊆ Finset.range 256 := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact (Finset.card_le_card hsub).trans (by simp)
  have hpow : (4 : ℝ) ^ (n.primeFactors.filter (fun p => p < 256)).card ≤ (4 : ℝ) ^ 256 :=
    pow_le_pow_right₀ (by norm_num) hcard
  exact h1.trans (mul_le_mul_of_nonneg_right hpow (by positivity))

/-! ### 2. Grid Multiplicity Bound and Single-Arc Energy -/

private lemma grid_multiplicity_bound_local {G : AddCircle (1 : ℝ) → ℝ}
    (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x) {M : ℝ} (hGb : ∀ x, G x ≤ M)
    {k : ℕ} (hk : 1 ≤ k) {h : ℝ} (hkh : (k : ℝ) ≤ h) (β : ℝ) :
    ∑ j ∈ Finset.range k,
      ∫ t in -(1 / h)..(1 / h), G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) ≤
      2 * ∫ x : AddCircle (1 : ℝ), G x ∂haarAddCircle := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hh0 : 0 < h := lt_of_lt_of_le hk0 hkh
  have hinv_le : 1 / h ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hk0 hkh
  have hint_g (α a b : ℝ) :
      IntervalIntegrable (fun t : ℝ => G ((α + t : ℝ) : AddCircle (1 : ℝ))) volume a b := by
    have hm : Measurable (fun t : ℝ => G ((α + t : ℝ) : AddCircle (1 : ℝ))) :=
      hGm.comp ((QuotientAddGroup.continuous_mk).measurable.comp (measurable_const.add measurable_id))
    refine (intervalIntegrable_const (c := max M 0)).mono_fun hm.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 _), Real.norm_eq_abs, abs_of_nonneg (le_max_right M 0)]
    exact (hGb _).trans (le_max_left M 0)
  have hstep1 (j : ℕ) :
      ∫ t in -(1 / h)..(1 / h), G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) ≤
      ∫ t in -(1 / (k : ℝ))..(1 / (k : ℝ)),
        G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) := by
    have s1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_g (β + (j : ℝ) / (k : ℝ)) (-(1 / (k : ℝ))) (-(1 / h)))
      (hint_g (β + (j : ℝ) / (k : ℝ)) (-(1 / h)) (1 / h))
    have s2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_g (β + (j : ℝ) / (k : ℝ)) (-(1 / (k : ℝ))) (1 / h))
      (hint_g (β + (j : ℝ) / (k : ℝ)) (1 / h) (1 / (k : ℝ)))
    have ha : 0 ≤ ∫ t in -(1 / (k : ℝ))..-(1 / h),
        G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => hG0 _)
    have hb : 0 ≤ ∫ t in (1 / h)..(1 / (k : ℝ)),
        G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) :=
      intervalIntegral.integral_nonneg hinv_le (fun _ _ => hG0 _)
    linarith
  have hunit (α : ℝ) :
      ∫ y in α..(α + 1), G (y : AddCircle (1 : ℝ)) =
      ∫ x : AddCircle (1 : ℝ), G x ∂haarAddCircle := by
    have hper : Function.Periodic (fun y : ℝ => G (y : AddCircle (1 : ℝ))) 1 := fun y => by
      change G ((y + 1 : ℝ) : AddCircle (1 : ℝ)) = G (y : AddCircle (1 : ℝ))
      rw [AddCircle.coe_add_period]
    rw [hper.intervalIntegral_add_eq α 0, zero_add,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have h3 := AddCircle.integral_preimage (T := (1 : ℝ)) (t := (0 : ℝ)) (f := G)
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [← hvol]; simpa [zero_add] using h3
  have hpos_sum :
      ∑ j ∈ Finset.range k,
        ∫ t in (0 : ℝ)..(1 / (k : ℝ)),
          G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) =
      ∫ x : AddCircle (1 : ℝ), G x ∂haarAddCircle := by
    have hshift (j : ℕ) :
        ∫ t in (0 : ℝ)..(1 / (k : ℝ)),
          G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) =
        ∫ y in (β + (j : ℝ) / (k : ℝ))..(β + ((j + 1 : ℕ) : ℝ) / (k : ℝ)),
          G (y : AddCircle (1 : ℝ)) := by
      have h := intervalIntegral.integral_comp_add_left
        (fun y : ℝ => G (y : AddCircle (1 : ℝ))) (β + (j : ℝ) / (k : ℝ))
        (a := 0) (b := 1 / (k : ℝ))
      rw [h]; congr 1
      · ring
      · push_cast; field_simp [hk0.ne']; ring
    simp_rw [hshift]
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ => β + (j : ℝ) / (k : ℝ))
      (fun j _ => by simpa using hint_g 0 (β + (j : ℝ) / (k : ℝ)) (β + ((j + 1 : ℕ) : ℝ) / (k : ℝ)))]
    have h0 : β + ((0 : ℕ) : ℝ) / (k : ℝ) = β := by simp
    have hk1 : β + (k : ℝ) / (k : ℝ) = β + 1 := by field_simp [hk0.ne']
    rw [h0, hk1, hunit β]
  have hneg_sum :
      ∑ j ∈ Finset.range k,
        ∫ t in -(1 / (k : ℝ))..(0 : ℝ),
          G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) =
      ∫ x : AddCircle (1 : ℝ), G x ∂haarAddCircle := by
    have hshift (j : ℕ) :
        ∫ t in -(1 / (k : ℝ))..(0 : ℝ),
          G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) =
        ∫ y in ((β - 1 / (k : ℝ)) + (j : ℝ) / (k : ℝ))..((β - 1 / (k : ℝ)) + ((j + 1 : ℕ) : ℝ) / (k : ℝ)),
          G (y : AddCircle (1 : ℝ)) := by
      have h := intervalIntegral.integral_comp_add_left
        (fun y : ℝ => G (y : AddCircle (1 : ℝ))) (β + (j : ℝ) / (k : ℝ))
        (a := -(1 / (k : ℝ))) (b := 0)
      rw [h]; congr 1
      · ring
      · push_cast; field_simp [hk0.ne']; ring
    simp_rw [hshift]
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ => (β - 1 / (k : ℝ)) + (j : ℝ) / (k : ℝ))
      (fun j _ => by
        simpa using hint_g 0 ((β - 1 / (k : ℝ)) + (j : ℝ) / (k : ℝ))
          ((β - 1 / (k : ℝ)) + ((j + 1 : ℕ) : ℝ) / (k : ℝ)))]
    have h0 : (β - 1 / (k : ℝ)) + ((0 : ℕ) : ℝ) / (k : ℝ) = β - 1 / (k : ℝ) := by simp
    have hk1 : (β - 1 / (k : ℝ)) + (k : ℝ) / (k : ℝ) = (β - 1 / (k : ℝ)) + 1 := by
      field_simp [hk0.ne']
    rw [h0, hk1, hunit (β - 1 / (k : ℝ))]
  have hsplit (j : ℕ) :
      ∫ t in -(1 / (k : ℝ))..(1 / (k : ℝ)),
        G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) =
      (∫ t in -(1 / (k : ℝ))..(0 : ℝ),
        G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))) +
      (∫ t in (0 : ℝ)..(1 / (k : ℝ)),
        G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))) := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (hint_g (β + (j : ℝ) / (k : ℝ)) (-(1 / (k : ℝ))) 0)
      (hint_g (β + (j : ℝ) / (k : ℝ)) 0 (1 / (k : ℝ)))
  calc ∑ j ∈ Finset.range k,
        ∫ t in -(1 / h)..(1 / h), G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))
      ≤ ∑ j ∈ Finset.range k,
          ∫ t in -(1 / (k : ℝ))..(1 / (k : ℝ)),
            G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) :=
        Finset.sum_le_sum (fun j _ => hstep1 j)
    _ = (∑ j ∈ Finset.range k,
          ∫ t in -(1 / (k : ℝ))..(0 : ℝ),
            G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))) +
        (∑ j ∈ Finset.range k,
          ∫ t in (0 : ℝ)..(1 / (k : ℝ)),
            G ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))) := by
        simp_rw [hsplit, Finset.sum_add_distrib]
    _ = 2 * ∫ x : AddCircle (1 : ℝ), G x ∂haarAddCircle := by rw [hneg_sum, hpos_sum]; ring

private lemma natAbs_cast_eq_abs (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rcases Int.natAbs_eq z with h | h
  · have hR : (z : ℝ) = (z.natAbs : ℝ) := by simpa using congrArg (Int.cast : ℤ → ℝ) h
    rw [hR, abs_of_nonneg (Nat.cast_nonneg _)]
  · have hR : (z : ℝ) = -(z.natAbs : ℝ) := by simpa using congrArg (Int.cast : ℤ → ℝ) h
    rw [hR, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma intervalIntegrable_finset_sum_local {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_local {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    have h1 := hf x (Finset.mem_insert_self x s)
    have h2 := intervalIntegrable_finset_sum_local s f a b (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add h1 h2, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma coe_add_int_circle (x : ℝ) (z : ℤ) :
    ((x + (z : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
  rw [AddCircle.coe_add]
  have hz : ((z : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨z, by simp⟩
  rw [hz, add_zero]

private lemma continuous_majorProfile {H : ℝ} (hH : 0 < H) (q : ℕ) :
    Continuous (fun u : ℝ => majorProfile H q u) := by
  have hfun : (fun u : ℝ => majorProfile H q u) =
      fun u : ℝ => (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
        (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)⁻¹ := by
    ext u; unfold majorProfile; rw [div_eq_mul_inv]
  rw [hfun]
  have hd : Continuous (fun u : ℝ => ((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I) :=
    continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  exact continuous_const.mul (hd.inv₀ fun u h0 => by
    have hre : (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I).re = H⁻¹ := by
      simp [Complex.mul_re]
    rw [h0, Complex.zero_re] at hre
    exact (inv_pos.mpr hH).ne' hre.symm)

private lemma norm_majorProfile_sq_le_Hsq {H : ℝ} (hH : 0 < H) {q : ℕ} (hq : 1 ≤ q) (u : ℝ) :
    ‖majorProfile H q u‖ ^ 2 ≤ H ^ 2 / (q.totient : ℝ) ^ 2 := by
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hnorm : ‖majorProfile H q u‖ ≤ H / (q.totient : ℝ) := by
    unfold majorProfile
    rw [norm_div, norm_div, Complex.norm_natCast]
    have hmu : ‖((moebius q : ℤ) : ℂ)‖ ≤ 1 := norm_moebius_le q
    have hden : H⁻¹ ≤ ‖((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖ := by
      have h1 := Complex.abs_re_le_norm (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)
      have hr : (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I).re = H⁻¹ := by
        simp [Complex.mul_re]
      rw [hr, abs_of_pos (inv_pos.mpr hH)] at h1; exact h1
    calc ‖((moebius q : ℤ) : ℂ)‖ / (q.totient : ℝ) /
          ‖((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖
        ≤ (1 / (q.totient : ℝ)) / H⁻¹ :=
          div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hmu hφ.le) (inv_pos.mpr hH) hden
      _ = H / (q.totient : ℝ) := by field_simp [hH.ne', hφ.ne']
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rwa [div_pow] at hsq

private lemma norm_majorProfile_sq_le_inv_sq {H : ℝ} {q : ℕ} (hq : 1 ≤ q) {u : ℝ} (hu : u ≠ 0) :
    ‖majorProfile H q u‖ ^ 2 ≤ 1 / ((q.totient : ℝ) ^ 2 * (4 * u ^ 2)) := by
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold majorProfile
  rw [norm_div, norm_div, Complex.norm_natCast]
  have hmu : ‖((moebius q : ℤ) : ℂ)‖ ≤ 1 := norm_moebius_le q
  have hden : 2 * |u| ≤ ‖((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖ := by
    have h1 := Complex.abs_im_le_norm (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)
    have hi : (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I).im = -(2 * Real.pi * u) := by
      simp [Complex.mul_im]
    rw [hi, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
    nlinarith [Real.pi_gt_three, abs_nonneg u]
  have hnorm : ‖((moebius q : ℤ) : ℂ)‖ / (q.totient : ℝ) /
      ‖((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖ ≤ 1 / ((q.totient : ℝ) * (2 * |u|)) := by
    calc ‖((moebius q : ℤ) : ℂ)‖ / (q.totient : ℝ) /
          ‖((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖
        ≤ (1 / (q.totient : ℝ)) / (2 * |u|) :=
          div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hmu hφ.le) (by positivity) hden
      _ = 1 / ((q.totient : ℝ) * (2 * |u|)) := by rw [div_div]
  have hsq := pow_le_pow_left₀ (by positivity) hnorm 2
  rw [one_div_pow, mul_pow, mul_pow, sq_abs] at hsq
  simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq

private lemma arcTerm_l2_full_circle_le {H : ℝ} (hH : 3 ≤ H) {i : ℕ × ℕ} (hi : i ∈ majorArcIndices (arcQ H)) :
    ∫ x : AddCircle (1 : ℝ), ‖arcTerm H (arcQ H) (majorProfile H) i x‖ ^ 2 ∂haarAddCircle ≤
      3 * H / (i.1.totient : ℝ) ^ 2 := by
  have hH0 : 0 < H := by linarith
  obtain ⟨hq_pos, _, _, _⟩ := mem_majorArcIndices.mp hi
  have hφ : (0 : ℝ) < (i.1.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_pos
  have hshift : ∫ x : AddCircle (1 : ℝ), ‖arcTerm H (arcQ H) (majorProfile H) i x‖ ^ 2 ∂haarAddCircle =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ‖if |u| ≤ arcWidth H (arcQ H) i.1 then majorProfile H i.1 u else 0‖ ^ 2 := by
    have h1 := MeasureTheory.integral_add_right_eq_self (μ := haarAddCircle)
      (fun x : AddCircle (1 : ℝ) => ‖arcTerm H (arcQ H) (majorProfile H) i x‖ ^ 2)
      (arcCenter i : AddCircle (1 : ℝ))
    rw [← h1]
    haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    have hhaar := AddCircle.integral_preimage (T := (1 : ℝ)) (t := (-1 / 2 : ℝ))
      (fun x : AddCircle (1 : ℝ) =>
        ‖arcTerm H (arcQ H) (majorProfile H) i (x + (arcCenter i : AddCircle (1 : ℝ)))‖ ^ 2)
    rw [hvol] at hhaar
    have hhaar' : ∫ x : AddCircle (1 : ℝ),
          ‖arcTerm H (arcQ H) (majorProfile H) i (x + (arcCenter i : AddCircle (1 : ℝ)))‖ ^ 2 ∂haarAddCircle =
        ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ‖arcTerm H (arcQ H) (majorProfile H) i ((u : AddCircle (1 : ℝ)) + (arcCenter i : AddCircle (1 : ℝ)))‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
      simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using hhaar.symm
    rw [hhaar']
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    have hu_ioc : u ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
      rwa [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hu
    have hcoord : arcCoordinate i ((u : AddCircle (1 : ℝ)) + (arcCenter i : AddCircle (1 : ℝ))) = u := by
      unfold arcCoordinate
      rw [add_sub_cancel_right]
      exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := (-1 / 2 : ℝ))
        (by simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using hu_ioc))
    unfold arcTerm; rw [hcoord]
  rw [hshift]
  let f : ℝ → ℝ := fun u => ‖if |u| ≤ arcWidth H (arcQ H) i.1 then majorProfile H i.1 u else 0‖ ^ 2
  have hf_le_H (u : ℝ) : f u ≤ H ^ 2 / (i.1.totient : ℝ) ^ 2 := by
    dsimp only [f]; split_ifs
    · exact norm_majorProfile_sq_le_Hsq hH0 hq_pos u
    · rw [norm_zero, zero_pow two_ne_zero]; positivity
  have hf_le_inv (u : ℝ) (hu : u ≠ 0) : f u ≤ 1 / ((i.1.totient : ℝ) ^ 2 * (4 * u ^ 2)) := by
    dsimp only [f]; split_ifs
    · exact norm_majorProfile_sq_le_inv_sq hq_pos hu
    · rw [norm_zero, zero_pow two_ne_zero]; positivity
  have hf_int (a b : ℝ) : IntervalIntegrable f volume a b := by
    have hM_cont : Continuous (fun u : ℝ => majorProfile H i.1 u) := continuous_majorProfile hH0 i.1
    have hm : Measurable f :=
      ((Measurable.ite (measurableSet_le measurable_abs measurable_const)
        hM_cont.measurable measurable_const).norm).pow_const 2
    refine (intervalIntegrable_const (c := H ^ 2 / (i.1.totient : ℝ) ^ 2)).mono_fun hm.aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hf_le_H u
  have h1H_le : 1 / H ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hH0 (by norm_num)]; linarith
  have hsplit : (∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f u) =
      (∫ u in (-1 / 2 : ℝ)..(-(1 / H)), f u) + (∫ u in (-(1 / H))..(1 / H), f u) +
      (∫ u in (1 / H)..(1 / 2 : ℝ), f u) := by
    symm
    rw [intervalIntegral.integral_add_adjacent_intervals (hf_int (-1 / 2) (-(1 / H))) (hf_int (-(1 / H)) (1 / H)),
      intervalIntegral.integral_add_adjacent_intervals (hf_int (-1 / 2) (1 / H)) (hf_int (1 / H) (1 / 2))]
  rw [hsplit]
  have hmid : (∫ u in (-(1 / H))..(1 / H), f u) ≤ 2 * H / (i.1.totient : ℝ) ^ 2 := by
    calc (∫ u in (-(1 / H))..(1 / H), f u)
        ≤ ∫ _u in (-(1 / H))..(1 / H), (H ^ 2 / (i.1.totient : ℝ) ^ 2) :=
          intervalIntegral.integral_mono_on (by linarith [show (0 : ℝ) < 1 / H by positivity])
            (hf_int _ _) intervalIntegrable_const (fun u _ => hf_le_H u)
      _ = (1 / H - -(1 / H)) * (H ^ 2 / (i.1.totient : ℝ) ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = 2 * H / (i.1.totient : ℝ) ^ 2 := by field_simp [hH0.ne', hφ.ne']; ring
  have hcont_inv2 : ContinuousOn (fun u : ℝ => 1 / ((i.1.totient : ℝ) ^ 2 * (4 * u ^ 2)))
      (Set.Icc (1 / H) (1 / 2 : ℝ)) := by
    refine continuousOn_const.div
      (continuousOn_const.mul (continuousOn_const.mul (continuousOn_id.pow 2))) fun u hu => ?_
    have hu0 : u ≠ 0 := by linarith [hu.1, show (0 : ℝ) < 1 / H by positivity]
    dsimp only
    exact mul_ne_zero (pow_ne_zero 2 hφ.ne') (mul_ne_zero four_ne_zero (pow_ne_zero 2 hu0))
  have hinv_int : (∫ u in (1 / H)..(1 / 2 : ℝ), 1 / ((i.1.totient : ℝ) ^ 2 * (4 * u ^ 2))) ≤
      H / (4 * (i.1.totient : ℝ) ^ 2) := by
    have hderiv : ∀ u ∈ Set.uIcc (1 / H) (1 / 2 : ℝ),
        HasDerivAt (fun t : ℝ => -(1 / (4 * (i.1.totient : ℝ) ^ 2 * t)))
          (1 / ((i.1.totient : ℝ) ^ 2 * (4 * u ^ 2))) u := fun u hu => by
      rw [Set.uIcc_of_le h1H_le] at hu
      have hu0 : u ≠ 0 := by linarith [hu.1, show (0 : ℝ) < 1 / H by positivity]
      have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu0
      have h2 := h1.const_mul (-(1 / (4 * (i.1.totient : ℝ) ^ 2)))
      convert h2 using 1
      · ext t; field_simp [hφ.ne']
      · field_simp [hu0, hφ.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_inv2.intervalIntegrable_of_Icc h1H_le)]
    have hsimp : -(1 / (4 * (i.1.totient : ℝ) ^ 2 * (1 / 2))) - -(1 / (4 * (i.1.totient : ℝ) ^ 2 * (1 / H))) =
        H / (4 * (i.1.totient : ℝ) ^ 2) - 1 / (2 * (i.1.totient : ℝ) ^ 2) := by
      field_simp [hH0.ne', hφ.ne']; ring
    rw [hsimp]
    have : 0 ≤ 1 / (2 * (i.1.totient : ℝ) ^ 2) := by positivity
    linarith
  have hright : (∫ u in (1 / H)..(1 / 2 : ℝ), f u) ≤ H / (4 * (i.1.totient : ℝ) ^ 2) := by
    have h1 := intervalIntegral.integral_mono_on h1H_le (hf_int _ _)
      (hcont_inv2.intervalIntegrable_of_Icc h1H_le)
      (fun u hu => hf_le_inv u (by linarith [hu.1, show (0 : ℝ) < 1 / H by positivity]))
    exact h1.trans hinv_int
  have hleft : (∫ u in (-1 / 2 : ℝ)..(-(1 / H)), f u) ≤ H / (4 * (i.1.totient : ℝ) ^ 2) := by
    have hcomp : (∫ u in (-1 / 2 : ℝ)..(-(1 / H)), f u) = ∫ u in (1 / H)..(1 / 2 : ℝ), f (-u) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]
      exact (intervalIntegral.integral_comp_neg f (a := 1 / H) (b := (1 / 2 : ℝ))).symm
    rw [hcomp]
    have hInt_neg : IntervalIntegrable (fun u => f (-u)) volume (1 / H) (1 / 2 : ℝ) := by
      have hm : Measurable (fun u : ℝ => f (-u)) := by
        have hM_cont := continuous_majorProfile hH0 i.1
        have hfm : Measurable f :=
          ((Measurable.ite (measurableSet_le measurable_abs measurable_const)
            hM_cont.measurable measurable_const).norm).pow_const 2
        exact hfm.comp measurable_neg
      refine (intervalIntegrable_const (c := H ^ 2 / (i.1.totient : ℝ) ^ 2)).mono_fun hm.aestronglyMeasurable ?_
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hf_le_H (-u)
    have h1 := intervalIntegral.integral_mono_on h1H_le hInt_neg
      (hcont_inv2.intervalIntegrable_of_Icc h1H_le)
      (fun u hu => by
        have hu0 : -u ≠ 0 := by linarith [hu.1, show (0 : ℝ) < 1 / H by positivity]
        simpa [neg_sq] using hf_le_inv (-u) hu0)
    exact h1.trans hinv_int
  have hadd : H / (4 * (i.1.totient : ℝ) ^ 2) + 2 * H / (i.1.totient : ℝ) ^ 2 +
      H / (4 * (i.1.totient : ℝ) ^ 2) ≤ 3 * H / (i.1.totient : ℝ) ^ 2 := by
    have h0 : 0 ≤ H / (i.1.totient : ℝ) ^ 2 := by positivity
    linarith [show H / (4 * (i.1.totient : ℝ) ^ 2) = (1 / 4) * (H / (i.1.totient : ℝ) ^ 2) by ring,
      show 2 * H / (i.1.totient : ℝ) ^ 2 = 2 * (H / (i.1.totient : ℝ) ^ 2) by ring,
      show 3 * H / (i.1.totient : ℝ) ^ 2 = 3 * (H / (i.1.totient : ℝ) ^ 2) by ring]
  linarith

/-! ### 3. Far-Arc Decay Bound -/

private lemma abs_equivIoc_le_half (x : AddCircle (1 : ℝ)) :
    |(AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) x : ℝ)| ≤ 1 / 2 := by
  haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hmem := (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) x).2
  rw [Set.mem_Ioc] at hmem
  exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private lemma abs_equivIoc_shift_ge {u t : ℝ} (hu : |u| ≤ 1 / 2) (ht1 : |t| ≤ 1 / 4) (ht2 : |t| ≤ |u| / 2) :
    |u| / 2 ≤ |(AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) ((u + t : ℝ) : AddCircle (1 : ℝ)) : ℝ)| := by
  haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  set v : ℝ := (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) ((u + t : ℝ) : AddCircle (1 : ℝ)) : ℝ)
  have hv_le : |v| ≤ 1 / 2 := abs_equivIoc_le_half _
  have hv_coe : (v : AddCircle (1 : ℝ)) = ((u + t : ℝ) : AddCircle (1 : ℝ)) := AddCircle.coe_equivIoc
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k • (1 : ℝ) = v - (u + t) := by
    rw [← AddCircle.coe_eq_zero_iff, AddCircle.coe_sub, hv_coe, sub_self]
  rw [zsmul_eq_mul, mul_one] at hk
  have hut : |u + t| ≤ 3 / 4 := (abs_add_le u t).trans (by linarith)
  have hk_lt : |(k : ℝ)| < 2 := by
    rw [hk]
    calc |v - (u + t)| ≤ |v| + |u + t| := abs_sub v (u + t)
      _ ≤ 1 / 2 + 3 / 4 := add_le_add hv_le hut
      _ < 2 := by norm_num
  have hk_int : |k| < (2 : ℤ) := by exact_mod_cast hk_lt
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by rw [abs_lt] at hk_int; omega
  rcases hk_cases with rfl | rfl | rfl
  · -- k = -1: v = u + t - 1
    have hv_eq : v = u + t - 1 := by push_cast at hk; linarith
    have hv_ge : 1 / 4 ≤ |v| := by
      have h1 := abs_le.mp hut
      rw [hv_eq, abs_of_nonpos (by linarith [h1.2])]; linarith [h1.2]
    linarith
  · -- k = 0: v = u + t
    have hv_eq : v = u + t := by push_cast at hk; linarith
    rw [hv_eq]
    have h1 : |u| - |t| ≤ |u + t| := by
      have := abs_sub_abs_le_abs_sub u (-t)
      simpa [sub_neg_eq_add, abs_neg] using this
    linarith
  · -- k = 1: v = u + t + 1
    have hv_eq : v = u + t + 1 := by push_cast at hk; linarith
    have hv_ge : 1 / 4 ≤ |v| := by
      have h1 := abs_le.mp hut
      rw [hv_eq, abs_of_nonneg (by linarith [h1.1])]; linarith [h1.1]
    linarith

set_option maxHeartbeats 600000 in
private lemma far_arc_grid_sum_le {H : ℝ} (hH : 3 ≤ H) {k_step : ℕ} (hk : 1 ≤ k_step)
    {h_grid : ℝ} (hkh : (k_step : ℝ) ≤ h_grid) (β : ℝ)
    {i : ℕ × ℕ} (hi : i ∈ majorArcIndices (arcQ H))
    (hfar : 2 * (k_step : ℝ) / h_grid <
      |(AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (((k_step : ℝ) * (β - arcCenter i) : ℝ) : AddCircle (1 : ℝ)) : ℝ)|) :
    let dm := |(AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (((k_step : ℝ) * (β - arcCenter i) : ℝ) : AddCircle (1 : ℝ)) : ℝ)|
    ∑ j ∈ Finset.range k_step,
      ∫ t in -(1 / h_grid)..(1 / h_grid),
        ‖arcTerm H (arcQ H) (majorProfile H) i ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
      (10 * (k_step : ℝ) ^ 2 / h_grid) / ((i.1.totient : ℝ) ^ 2 * dm ^ 2) := by
  intro dm
  haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hH0 : 0 < H := by linarith
  obtain ⟨hq_pos, _, _, _⟩ := mem_majorArcIndices.mp hi
  have hkR : (0 : ℝ) < (k_step : ℝ) := by exact_mod_cast hk
  have hh0 : 0 < h_grid := lt_of_lt_of_le hkR hkh
  have hφ : (0 : ℝ) < (i.1.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_pos
  set r : ℝ := (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (((k_step : ℝ) * (β - arcCenter i) : ℝ) : AddCircle (1 : ℝ)) : ℝ)
  have hr_abs : |r| = dm := rfl
  have hr_le : |r| ≤ 1 / 2 := abs_equivIoc_le_half _
  have hdm_pos : 0 < dm := lt_trans (by positivity) hfar
  have h4kh : 4 * (k_step : ℝ) < h_grid := by
    have h1 : 2 * (k_step : ℝ) / h_grid < 1 / 2 := lt_of_lt_of_le hfar hr_le
    rw [div_lt_iff₀ hh0] at h1; linarith
  have hinv_h_lt : 1 / h_grid < 1 / (4 * (k_step : ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) h4kh
  have hinv_h_quarter : 1 / h_grid ≤ 1 / 4 := by
    have h1 : (4 : ℝ) ≤ 4 * (k_step : ℝ) := by
      have : (1 : ℝ) ≤ (k_step : ℝ) := by exact_mod_cast hk
      linarith
    exact (hinv_h_lt.le).trans (one_div_le_one_div_of_le (by norm_num) h1)
  let uj : ℕ → ℝ := fun j => arcCoordinate i ((β + (j : ℝ) / (k_step : ℝ) : ℝ) : AddCircle (1 : ℝ))
  have huj_le (j : ℕ) : |uj j| ≤ 1 / 2 := abs_equivIoc_le_half _
  have hex_nj (j : ℕ) : ∃ nj : ℤ, (k_step : ℝ) * uj j = (nj : ℝ) + r := by
    have hcoe_u : ((uj j : ℝ) : AddCircle (1 : ℝ)) =
        ((β + (j : ℝ) / (k_step : ℝ) - arcCenter i : ℝ) : AddCircle (1 : ℝ)) := by
      dsimp only [uj, arcCoordinate]
      rw [AddCircle.coe_equivIoc, AddCircle.coe_sub]
    have hcoe_r : (r : AddCircle (1 : ℝ)) = (((k_step : ℝ) * (β - arcCenter i) : ℝ) : AddCircle (1 : ℝ)) :=
      AddCircle.coe_equivIoc
    have hmul_eq : (((k_step : ℝ) * uj j : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ)) := by
      have h1 : (((k_step : ℝ) * uj j : ℝ) : AddCircle (1 : ℝ)) = k_step • ((uj j : ℝ) : AddCircle (1 : ℝ)) := by
        rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
      rw [h1, hcoe_u, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, hcoe_r]
      have hdiff : (k_step : ℝ) * (β + (j : ℝ) / (k_step : ℝ) - arcCenter i) =
          (k_step : ℝ) * (β - arcCenter i) + ((j : ℤ) : ℝ) := by
        rw [Int.cast_natCast]; field_simp [hkR.ne']; ring
      rw [hdiff, coe_add_int_circle]
    have hz : (((k_step : ℝ) * uj j - r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, hmul_eq, sub_self]
    obtain ⟨nj, hnj⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    rw [zsmul_eq_mul, mul_one] at hnj
    exact ⟨nj, by linarith⟩
  choose nj hnj using hex_nj
  have hnj_inj : ∀ j1 ∈ Finset.range k_step, ∀ j2 ∈ Finset.range k_step, nj j1 = nj j2 → j1 = j2 := by
    intro j1 hj1 j2 hj2 heq
    rw [Finset.mem_range] at hj1 hj2
    have hu_eq : uj j1 = uj j2 := by
      have h1 : (k_step : ℝ) * uj j1 = (k_step : ℝ) * uj j2 := by rw [hnj j1, hnj j2, heq]
      exact mul_left_cancel₀ hkR.ne' h1
    have hcoe : ((β + (j1 : ℝ) / (k_step : ℝ) - arcCenter i : ℝ) : AddCircle (1 : ℝ)) =
        ((β + (j2 : ℝ) / (k_step : ℝ) - arcCenter i : ℝ) : AddCircle (1 : ℝ)) := by
      have h1 : ((uj j1 : ℝ) : AddCircle (1 : ℝ)) =
          ((β + (j1 : ℝ) / (k_step : ℝ) - arcCenter i : ℝ) : AddCircle (1 : ℝ)) := by
        dsimp only [uj, arcCoordinate]; rw [AddCircle.coe_equivIoc, AddCircle.coe_sub]
      have h2 : ((uj j2 : ℝ) : AddCircle (1 : ℝ)) =
          ((β + (j2 : ℝ) / (k_step : ℝ) - arcCenter i : ℝ) : AddCircle (1 : ℝ)) := by
        dsimp only [uj, arcCoordinate]; rw [AddCircle.coe_equivIoc, AddCircle.coe_sub]
      rw [← h1, ← h2, hu_eq]
    have hz : ((((β + (j1 : ℝ) / (k_step : ℝ) - arcCenter i) -
        (β + (j2 : ℝ) / (k_step : ℝ) - arcCenter i)) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, hcoe, sub_self]
    obtain ⟨c, hc⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    rw [zsmul_eq_mul, mul_one] at hc
    have hdiff : ((j1 : ℤ) - (j2 : ℤ) : ℝ) = (c : ℝ) * (k_step : ℝ) := by
      have : ((j1 : ℝ) - (j2 : ℝ)) / (k_step : ℝ) = (c : ℝ) := by
        have hsub : (β + (j1 : ℝ) / (k_step : ℝ) - arcCenter i) -
            (β + (j2 : ℝ) / (k_step : ℝ) - arcCenter i) = ((j1 : ℝ) - (j2 : ℝ)) / (k_step : ℝ) := by ring
        linarith
      push_cast; field_simp [hkR.ne'] at this ⊢; linarith
    have hdiffZ : (j1 : ℤ) - (j2 : ℤ) = c * (k_step : ℤ) := by exact_mod_cast hdiff
    have hc0 : c = 0 := by nlinarith
    rw [hc0, zero_mul] at hdiffZ
    omega
  have huj_lb (j : ℕ) :
      (if nj j = 0 then dm / (k_step : ℝ) else |(nj j : ℝ)| / (2 * (k_step : ℝ))) ≤ |uj j| := by
    have h1 : (k_step : ℝ) * |uj j| = |(nj j : ℝ) + r| := by
      rw [← abs_of_pos hkR, ← abs_mul, hnj j]
    split_ifs with h0
    · rw [h0, Int.cast_zero, zero_add] at h1
      rw [div_le_iff₀ hkR, mul_comm]; linarith [hr_abs]
    · have hge1 : (1 : ℝ) ≤ |(nj j : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      have htri : |(nj j : ℝ)| - |r| ≤ |(nj j : ℝ) + r| := by
        have := abs_sub_abs_le_abs_sub (nj j : ℝ) (-r)
        simpa [sub_neg_eq_add, abs_neg] using this
      have hhalf : |(nj j : ℝ)| / 2 ≤ |(nj j : ℝ) + r| := by linarith
      rw [div_le_iff₀ (by positivity)]
      linarith
  have huj_gt (j : ℕ) : 2 / h_grid < |uj j| := by
    have hlb := huj_lb j
    split_ifs at hlb with h0
    · have h1 : 2 / h_grid < dm / (k_step : ℝ) := by
        rw [lt_div_iff₀ hkR]
        simpa [mul_div_assoc, mul_comm] using hfar
      linarith
    · have hge1 : (1 : ℝ) ≤ |(nj j : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      have h1 : 1 / (2 * (k_step : ℝ)) ≤ |(nj j : ℝ)| / (2 * (k_step : ℝ)) :=
        div_le_div_of_nonneg_right hge1 (by positivity)
      have h2 : 2 / h_grid < 1 / (2 * (k_step : ℝ)) := by
        rw [div_lt_div_iff₀ hh0 (by positivity)]; linarith
      linarith
  have hterm_int (j : ℕ) :
      ∫ t in -(1 / h_grid)..(1 / h_grid),
        ‖arcTerm H (arcQ H) (majorProfile H) i ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
      (2 / h_grid) / ((i.1.totient : ℝ) ^ 2 * (uj j) ^ 2) := by
    have hpt : ∀ t ∈ Set.Icc (-(1 / h_grid)) (1 / h_grid),
        ‖arcTerm H (arcQ H) (majorProfile H) i ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
        1 / ((i.1.totient : ℝ) ^ 2 * (uj j) ^ 2) := fun t ht => by
      have ht_abs : |t| ≤ 1 / h_grid := abs_le.mpr ⟨ht.1, ht.2⟩
      have hcoord_eq : arcCoordinate i ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) =
          (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) ((uj j + t : ℝ) : AddCircle (1 : ℝ)) : ℝ) := by
        unfold arcCoordinate
        congr 2
        have hu_c : (uj j : AddCircle (1 : ℝ)) =
            ((β + (j : ℝ) / (k_step : ℝ) : ℝ) : AddCircle (1 : ℝ)) - (arcCenter i : AddCircle (1 : ℝ)) :=
          AddCircle.coe_equivIoc
        conv_rhs => rw [AddCircle.coe_add, hu_c]
        rw [AddCircle.coe_add]; abel
      have hge : |uj j| / 2 ≤ |arcCoordinate i ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))| := by
        rw [hcoord_eq]
        exact abs_equivIoc_shift_ge (huj_le j) (ht_abs.trans hinv_h_quarter)
          (by linarith [ht_abs, huj_gt j, show (1 : ℝ) / h_grid = (2 / h_grid) / 2 by ring])
      have huj_pos : 0 < |uj j| := lt_trans (by positivity) (huj_gt j)
      have huj_sq_pos : 0 < (uj j) ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos huj_pos
      have hc_ne : arcCoordinate i ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hge; linarith
      unfold arcTerm
      split_ifs
      · refine (norm_majorProfile_sq_le_inv_sq hq_pos hc_ne).trans ?_
        have hsq : (uj j) ^ 2 ≤ 4 * (arcCoordinate i ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hge 2
          rw [div_pow, sq_abs, sq_abs] at h1; linarith
        exact one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hφ) huj_sq_pos)
          (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
      · rw [norm_zero, zero_pow two_ne_zero]; positivity
    have hInt : IntervalIntegrable (fun t : ℝ =>
        ‖arcTerm H (arcQ H) (majorProfile H) i ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2)
        volume (-(1 / h_grid)) (1 / h_grid) := by
      have hM_cont : Continuous (fun u : ℝ => majorProfile H i.1 u) := continuous_majorProfile hH0 i.1
      have hG_meas : Measurable (fun x : AddCircle (1 : ℝ) =>
          ‖arcTerm H (arcQ H) (majorProfile H) i x‖ ^ 2) := by
        unfold arcTerm
        exact ((Measurable.ite (measurableSet_le (measurable_arcCoordinate i).abs measurable_const)
          (hM_cont.measurable.comp (measurable_arcCoordinate i)) measurable_const).norm).pow_const 2
      have hm : Measurable (fun t : ℝ =>
          ‖arcTerm H (arcQ H) (majorProfile H) i ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) :=
        hG_meas.comp ((QuotientAddGroup.continuous_mk).measurable.comp (measurable_const.add measurable_id))
      refine (intervalIntegrable_const (c := H ^ 2 / (i.1.totient : ℝ) ^ 2)).mono_fun hm.aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      unfold arcTerm; split_ifs
      · exact norm_majorProfile_sq_le_Hsq hH0 hq_pos _
      · rw [norm_zero, zero_pow two_ne_zero]; positivity
    calc ∫ t in -(1 / h_grid)..(1 / h_grid),
          ‖arcTerm H (arcQ H) (majorProfile H) i ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2
        ≤ ∫ _t in -(1 / h_grid)..(1 / h_grid), (1 / ((i.1.totient : ℝ) ^ 2 * (uj j) ^ 2)) :=
          intervalIntegral.integral_mono_on (by linarith [show (0 : ℝ) < 1 / h_grid by positivity])
            hInt intervalIntegrable_const hpt
      _ = (1 / h_grid - -(1 / h_grid)) * (1 / ((i.1.totient : ℝ) ^ 2 * (uj j) ^ 2)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = (2 / h_grid) / ((i.1.totient : ℝ) ^ 2 * (uj j) ^ 2) := by ring
  have hsum_inv_u2 : ∑ j ∈ Finset.range k_step, (1 : ℝ) / ((uj j) ^ 2) ≤ 5 * (k_step : ℝ) ^ 2 / dm ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range k_step) (fun j => nj j = 0)]
    have hzero_part : ∑ j ∈ (Finset.range k_step).filter (fun j => nj j = 0), (1 : ℝ) / ((uj j) ^ 2) ≤
        (k_step : ℝ) ^ 2 / dm ^ 2 := by
      have hcard : ((Finset.range k_step).filter (fun j => nj j = 0)).card ≤ 1 :=
        Finset.card_le_one.mpr fun j1 hj1 j2 hj2 =>
          hnj_inj j1 (Finset.mem_filter.mp hj1).1 j2 (Finset.mem_filter.mp hj2).1
            ((Finset.mem_filter.mp hj1).2.trans (Finset.mem_filter.mp hj2).2.symm)
      have hpt : ∀ j ∈ (Finset.range k_step).filter (fun j => nj j = 0),
          (1 : ℝ) / ((uj j) ^ 2) ≤ (k_step : ℝ) ^ 2 / dm ^ 2 := fun j hj => by
        have h0 := (Finset.mem_filter.mp hj).2
        have hlb := huj_lb j; rw [ite_eq_left h0] at hlb
        have hsq := pow_le_pow_left₀ (by positivity) hlb 2
        rw [div_pow, sq_abs (uj j)] at hsq
        have hinv := one_div_le_one_div_of_le (div_pos (sq_pos_of_pos hdm_pos) (sq_pos_of_pos hkR)) hsq
        rwa [one_div_div] at hinv
      calc ∑ j ∈ (Finset.range k_step).filter (fun j => nj j = 0), (1 : ℝ) / ((uj j) ^ 2)
          ≤ ∑ _j ∈ (Finset.range k_step).filter (fun j => nj j = 0), ((k_step : ℝ) ^ 2 / dm ^ 2) :=
            Finset.sum_le_sum hpt
        _ = (((Finset.range k_step).filter (fun j => nj j = 0)).card : ℝ) * ((k_step : ℝ) ^ 2 / dm ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * ((k_step : ℝ) ^ 2 / dm ^ 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = (k_step : ℝ) ^ 2 / dm ^ 2 := one_mul _
    have hnz_part : ∑ j ∈ (Finset.range k_step).filter (fun j => ¬ nj j = 0), (1 : ℝ) / ((uj j) ^ 2) ≤
        16 * (k_step : ℝ) ^ 2 := by
      have hpt : ∀ j ∈ (Finset.range k_step).filter (fun j => ¬ nj j = 0),
          (1 : ℝ) / ((uj j) ^ 2) ≤ 4 * (k_step : ℝ) ^ 2 * (1 / ((nj j : ℝ) ^ 2)) := fun j hj => by
        have hne := (Finset.mem_filter.mp hj).2
        have hlb := huj_lb j; rw [ite_eq_right hne] at hlb
        have hpos : 0 < |(nj j : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hne)
        have hsq := pow_le_pow_left₀ (by positivity) hlb 2
        rw [div_pow, mul_pow, sq_abs, sq_abs] at hsq
        have hinv := one_div_le_one_div_of_le (div_pos (by rw [← sq_abs]; exact sq_pos_of_pos hpos) (by positivity)) hsq
        have hrew : 1 / ((nj j : ℝ) ^ 2 / (2 ^ 2 * (k_step : ℝ) ^ 2)) =
            4 * (k_step : ℝ) ^ 2 * (1 / ((nj j : ℝ) ^ 2)) := by
          field_simp [hpos.ne', hkR.ne']; ring
        linarith
      have hnz_sum : ∑ j ∈ (Finset.range k_step).filter (fun j => ¬ nj j = 0), (1 : ℝ) / ((nj j : ℝ) ^ 2) ≤ 4 := by
        let S := (Finset.range k_step).filter (fun j => ¬ nj j = 0)
        rw [← Finset.sum_filter_add_sum_filter_not S (fun j => 0 < nj j)]
        have hbound_side : ∀ (T : Finset ℕ), T ⊆ S →
            (∀ j1 ∈ T, ∀ j2 ∈ T, (nj j1).natAbs = (nj j2).natAbs → j1 = j2) →
            ∑ j ∈ T, (1 : ℝ) / ((nj j : ℝ) ^ 2) ≤ 2 := fun T hTS hTinj => by
          have hsub_img : T.image (fun j => (nj j).natAbs) ⊆ Finset.Icc 1 k_step := fun m hm => by
            rcases Finset.mem_image.mp hm with ⟨j, hjT, rfl⟩
            have hjS := hTS hjT
            have hne := (Finset.mem_filter.mp hjS).2
            have hm_pos : 1 ≤ (nj j).natAbs := Int.natAbs_pos.mpr hne
            have hm_le : ((nj j).natAbs : ℝ) ≤ (k_step : ℝ) := by
              have h1 : |(nj j : ℝ)| ≤ (k_step : ℝ) * |uj j| + |r| := by
                have heq : (nj j : ℝ) = (k_step : ℝ) * uj j - r := by linarith [hnj j]
                rw [heq]
                exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos hkR])
              have h2 : (k_step : ℝ) * |uj j| + |r| ≤ (k_step : ℝ) / 2 + 1 / 2 := by
                have := mul_le_mul_of_nonneg_left (huj_le j) hkR.le; linarith
              have h3 : (1 : ℝ) ≤ (k_step : ℝ) := by exact_mod_cast hk
              have h4 : ((nj j).natAbs : ℝ) = |(nj j : ℝ)| := natAbs_cast_eq_abs (nj j)
              linarith
            exact Finset.mem_Icc.mpr ⟨hm_pos, by exact_mod_cast hm_le⟩
          have heq_abs : ∑ j ∈ T, (1 : ℝ) / ((nj j : ℝ) ^ 2) =
              ∑ m ∈ T.image (fun j => (nj j).natAbs), (1 : ℝ) / ((m : ℝ) ^ 2) := by
            rw [Finset.sum_image hTinj]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hsq : ((nj j).natAbs : ℝ) ^ 2 = (nj j : ℝ) ^ 2 := by
              rw [natAbs_cast_eq_abs, sq_abs]
            rw [hsq]
          rw [heq_abs]
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by positivity)).trans
            (by simpa using sum_Icc_inv_sq_le (a := 1) le_rfl k_step)
        have hpos_bd := hbound_side (S.filter (fun j => 0 < nj j)) (Finset.filter_subset _ _) fun j1 h1 j2 h2 habs => by
          have hp1 := (Finset.mem_filter.mp h1).2
          have hp2 := (Finset.mem_filter.mp h2).2
          have heq : nj j1 = nj j2 := by omega
          exact hnj_inj j1 (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
            j2 (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1 heq
        have hneg_bd := hbound_side (S.filter (fun j => ¬ 0 < nj j)) (Finset.filter_subset _ _) fun j1 h1 j2 h2 habs => by
          have hne1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have hne2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          have hn1 := (Finset.mem_filter.mp h1).2
          have hn2 := (Finset.mem_filter.mp h2).2
          have heq : nj j1 = nj j2 := by omega
          exact hnj_inj j1 (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
            j2 (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1 heq
        linarith
      calc ∑ j ∈ (Finset.range k_step).filter (fun j => ¬ nj j = 0), (1 : ℝ) / ((uj j) ^ 2)
          ≤ ∑ j ∈ (Finset.range k_step).filter (fun j => ¬ nj j = 0),
              4 * (k_step : ℝ) ^ 2 * (1 / ((nj j : ℝ) ^ 2)) := Finset.sum_le_sum hpt
        _ = 4 * (k_step : ℝ) ^ 2 * ∑ j ∈ (Finset.range k_step).filter (fun j => ¬ nj j = 0),
              (1 : ℝ) / ((nj j : ℝ) ^ 2) := by rw [← Finset.mul_sum]
        _ ≤ 4 * (k_step : ℝ) ^ 2 * 4 := mul_le_mul_of_nonneg_left hnz_sum (by positivity)
        _ = 16 * (k_step : ℝ) ^ 2 := by ring
    have h16_le : 16 * (k_step : ℝ) ^ 2 ≤ 4 * (k_step : ℝ) ^ 2 / dm ^ 2 := by
      have hdm2 : dm ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ (abs_nonneg r) hr_le 2
        rw [hr_abs] at this; norm_num at this; exact this
      rw [le_div_iff₀ (sq_pos_of_pos hdm_pos)]
      nlinarith [sq_nonneg (k_step : ℝ)]
    have hadd5 : (k_step : ℝ) ^ 2 / dm ^ 2 + 4 * (k_step : ℝ) ^ 2 / dm ^ 2 = 5 * (k_step : ℝ) ^ 2 / dm ^ 2 := by ring
    linarith
  calc ∑ j ∈ Finset.range k_step,
        ∫ t in -(1 / h_grid)..(1 / h_grid),
          ‖arcTerm H (arcQ H) (majorProfile H) i ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2
      ≤ ∑ j ∈ Finset.range k_step, (2 / h_grid) / ((i.1.totient : ℝ) ^ 2 * (uj j) ^ 2) :=
        Finset.sum_le_sum fun j _ => hterm_int j
    _ = ((2 / h_grid) / (i.1.totient : ℝ) ^ 2) * ∑ j ∈ Finset.range k_step, (1 : ℝ) / ((uj j) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ((2 / h_grid) / (i.1.totient : ℝ) ^ 2) * (5 * (k_step : ℝ) ^ 2 / dm ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_inv_u2 (by positivity)
    _ = (10 * (k_step : ℝ) ^ 2 / h_grid) / ((i.1.totient : ℝ) ^ 2 * dm ^ 2) := by ring

/-! ### 4. Per-Modulus Sum over `a < q` and Final `Jhigh` Bound -/

set_option maxHeartbeats 800000 in
private lemma sum_a_grid_integral_le {H : ℝ} (hH : 3 ≤ H) {k_step : ℕ} (hk : 1 ≤ k_step)
    {h_grid : ℝ} (hkh : (k_step : ℝ) ≤ h_grid) (hh_lo : H / 8 ≤ h_grid) (hh_hi : h_grid ≤ H)
    (β : ℝ) {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ arcQ H) :
    ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ∑ j ∈ Finset.range k_step,
        ∫ t in -(1 / h_grid)..(1 / h_grid),
          ‖arcTerm H (arcQ H) (majorProfile H) (q, a)
            ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
      23 * H * (Nat.gcd q k_step : ℝ) / (q.totient : ℝ) ^ 2 +
      272 * (k_step : ℝ) * (q : ℝ) / (q.totient : ℝ) ^ 2 := by
  haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hH0 : 0 < H := by linarith
  have hkR : (0 : ℝ) < (k_step : ℝ) := by exact_mod_cast hk
  have hh0 : 0 < h_grid := lt_of_lt_of_le hkR hkh
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
  set g := Nat.gcd q k_step
  set q' := q / g
  set k' := k_step / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k_step hq1
  have hqg : q' * g = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q k_step)
  have hkg : k' * g = k_step := Nat.div_mul_cancel (Nat.gcd_dvd_right q k_step)
  have hq'_pos : 0 < q' := Nat.pos_of_dvd_of_pos ⟨g, hqg.symm⟩ hq1
  have hq'R : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hcop_kq' : Nat.Coprime k' q' := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  let fA : ℕ → ℝ := fun a =>
    ∑ j ∈ Finset.range k_step,
      ∫ t in -(1 / h_grid)..(1 / h_grid),
        ‖arcTerm H (arcQ H) (majorProfile H) (q, a)
          ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2
  let dm : ℕ → ℝ := fun m =>
    |(AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (((k_step : ℝ) * β - (m : ℝ) / (q' : ℝ) : ℝ) : AddCircle (1 : ℝ)) : ℝ)|
  let δ0 : ℝ := 2 * (k_step : ℝ) / h_grid
  have hδ0_pos : 0 < δ0 := by positivity
  -- Fiber map a ↦ (k' * a) % q'
  have hdm_eq (a : ℕ) :
      |(AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ)
        (((k_step : ℝ) * (β - arcCenter (q, a)) : ℝ) : AddCircle (1 : ℝ)) : ℝ)| =
      dm ((k' * a) % q') := by
    dsimp only [dm, arcCenter]
    congr 3
    have hdiv := Nat.div_add_mod (k' * a) q'
    have hfrac : (k_step : ℝ) * ((a : ℝ) / (q : ℝ)) =
        (((k' * a) / q' : ℕ) : ℝ) + (((k' * a) % q' : ℕ) : ℝ) / (q' : ℝ) := by
      have h1 : (k' : ℝ) * (a : ℝ) = (q' : ℝ) * (((k' * a) / q' : ℕ) : ℝ) + (((k' * a) % q' : ℕ) : ℝ) := by
        exact_mod_cast hdiv.symm
      have hq_cast : (q : ℝ) = (q' : ℝ) * (g : ℝ) := by exact_mod_cast hqg.symm
      have hk_cast : (k_step : ℝ) = (k' : ℝ) * (g : ℝ) := by exact_mod_cast hkg.symm
      rw [hq_cast, hk_cast]
      field_simp [hq'R.ne', hgR.ne']
      linarith
    have hdiff : (k_step : ℝ) * (β - (a : ℝ) / (q : ℝ)) =
        ((k_step : ℝ) * β - (((k' * a) % q' : ℕ) : ℝ) / (q' : ℝ)) +
        ((-(((k' * a) / q' : ℕ) : ℤ) : ℤ) : ℝ) := by
      have hcz : ((-(((k' * a) / q' : ℕ) : ℤ) : ℤ) : ℝ) = -(((k' * a) / q' : ℕ) : ℝ) := by
        rw [Int.cast_neg, Int.cast_natCast]
      rw [hcz]; linarith
    rw [hdiff]
    exact coe_add_int_circle _ (-(((k' * a) / q' : ℕ) : ℤ))
  have hfiber_card (m : ℕ) :
      (((Finset.range q).filter (fun a => a.Coprime q)).filter (fun a => (k' * a) % q' = m)).card ≤ g := by
    let F := ((Finset.range q).filter (fun a => a.Coprime q)).filter (fun a => (k' * a) % q' = m)
    have hinj : Set.InjOn (fun a : ℕ => a / q') (F : Set ℕ) := by
      intro a1 ha1 a2 ha2 heq
      dsimp only at heq
      have hm1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha1)).2
      have hm2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha2)).2
      have hmod_eq : k' * a1 ≡ k' * a2 [MOD q'] := hm1.trans hm2.symm
      have ha_mod : a1 ≡ a2 [MOD q'] := Nat.ModEq.cancel_left_of_coprime hcop_kq'.symm hmod_eq
      have h1 := Nat.div_add_mod a1 q'
      have h2 := Nat.div_add_mod a2 q'
      change a1 % q' = a2 % q' at ha_mod
      rw [← h1, ← h2, heq, ha_mod]
    have hsub : F.image (fun a => a / q') ⊆ Finset.range g := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨a, haF, rfl⟩
      have ha_lt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp haF).1).1
      exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hq'_pos).mpr (by rwa [mul_comm, hqg]))
    calc F.card = (F.image (fun a => a / q')).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range g).card := Finset.card_le_card hsub
      _ = g := Finset.card_range g
  -- Bound fA a uniformly in terms of m = (k' * a) % q'
  let boundM : ℕ → ℝ := fun m =>
    if dm m ≤ δ0 then 6 * H / (q.totient : ℝ) ^ 2
    else (10 * (k_step : ℝ) ^ 2 / h_grid) / ((q.totient : ℝ) ^ 2 * (dm m) ^ 2)
  have hfA_le (a : ℕ) (ha : a ∈ (Finset.range q).filter (fun a => a.Coprime q)) :
      fA a ≤ boundM ((k' * a) % q') := by
    have ha_lt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have ha_cop : a.Coprime q := (Finset.mem_filter.mp ha).2
    have hi : (q, a) ∈ majorArcIndices (arcQ H) := mem_majorArcIndices.mpr ⟨hq1, hqQ, ha_lt, ha_cop⟩
    dsimp only [boundM]
    by_cases hnear : dm ((k' * a) % q') ≤ δ0
    · rw [ite_eq_left hnear]
      have hM_cont : Continuous (fun u : ℝ => majorProfile H q u) := continuous_majorProfile hH0 q
      have hGm : Measurable (fun x : AddCircle (1 : ℝ) =>
          ‖arcTerm H (arcQ H) (majorProfile H) (q, a) x‖ ^ 2) := by
        unfold arcTerm
        exact ((Measurable.ite (measurableSet_le (measurable_arcCoordinate (q, a)).abs measurable_const)
          (hM_cont.measurable.comp (measurable_arcCoordinate (q, a))) measurable_const).norm).pow_const 2
      have hGb : ∀ x : AddCircle (1 : ℝ),
          ‖arcTerm H (arcQ H) (majorProfile H) (q, a) x‖ ^ 2 ≤ H ^ 2 / (q.totient : ℝ) ^ 2 := fun x => by
        unfold arcTerm; split_ifs
        · exact norm_majorProfile_sq_le_Hsq hH0 hq1 _
        · rw [norm_zero, zero_pow two_ne_zero]; positivity
      have hmult := grid_multiplicity_bound_local hGm (fun _ => sq_nonneg _) hGb hk hkh β
      have hfull := arcTerm_l2_full_circle_le hH hi
      dsimp only [fA]
      have h23 : 2 * (3 * H / (q.totient : ℝ) ^ 2) = 6 * H / (q.totient : ℝ) ^ 2 := by ring
      linarith
    · rw [ite_eq_right hnear]
      push Not at hnear
      have hfar' : 2 * (k_step : ℝ) / h_grid <
          |(AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ)
            (((k_step : ℝ) * (β - arcCenter (q, a)) : ℝ) : AddCircle (1 : ℝ)) : ℝ)| := by
        rw [hdm_eq a]; exact hnear
      have h1 := far_arc_grid_sum_le hH hk hkh β hi hfar'
      dsimp only at h1
      rw [hdm_eq a] at h1
      exact h1
  -- Group sum over a by m = (k' * a) % q' ∈ range q'
  have hgroup : ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), fA a ≤
      (g : ℝ) * ∑ m ∈ Finset.range q', boundM m := by
    have hmap : ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q), (k' * a) % q' ∈ Finset.range q' :=
      fun a _ => Finset.mem_range.mpr (Nat.mod_lt _ hq'_pos)
    calc ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), fA a
        ≤ ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), boundM ((k' * a) % q') :=
          Finset.sum_le_sum hfA_le
      _ = ∑ m ∈ Finset.range q',
            ∑ _a ∈ ((Finset.range q).filter (fun a => a.Coprime q)).filter (fun a => (k' * a) % q' = m),
              boundM m := by
          rw [← Finset.sum_fiberwise_of_maps_to hmap]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a ha => by
            rw [(Finset.mem_filter.mp ha).2]
      _ = ∑ m ∈ Finset.range q',
            ((((Finset.range q).filter (fun a => a.Coprime q)).filter (fun a => (k' * a) % q' = m)).card : ℝ) *
              boundM m := by
          refine Finset.sum_congr rfl fun m _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.range q', (g : ℝ) * boundM m := by
          refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber_card m) ?_
          dsimp only [boundM]; split_ifs <;> positivity
      _ = (g : ℝ) * ∑ m ∈ Finset.range q', boundM m := by rw [← Finset.mul_sum]
  -- Parameterize m ∈ range q' via integer offsets vm
  set ρ : ℝ := (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (((q' : ℝ) * ((k_step : ℝ) * β) : ℝ) : AddCircle (1 : ℝ)) : ℝ)
  have hρ_le : |ρ| ≤ 1 / 2 := abs_equivIoc_le_half _
  let sm : ℕ → ℝ := fun m =>
    (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (((k_step : ℝ) * β - (m : ℝ) / (q' : ℝ) : ℝ) : AddCircle (1 : ℝ)) : ℝ)
  have hsm_abs (m : ℕ) : |sm m| = dm m := rfl
  have hsm_le (m : ℕ) : |sm m| ≤ 1 / 2 := abs_equivIoc_le_half _
  have hex_vm (m : ℕ) : ∃ vm : ℤ, (q' : ℝ) * sm m = (vm : ℝ) + ρ := by
    have hcoe_s : (sm m : AddCircle (1 : ℝ)) = (((k_step : ℝ) * β - (m : ℝ) / (q' : ℝ) : ℝ) : AddCircle (1 : ℝ)) :=
      AddCircle.coe_equivIoc
    have hcoe_ρ : (ρ : AddCircle (1 : ℝ)) = (((q' : ℝ) * ((k_step : ℝ) * β) : ℝ) : AddCircle (1 : ℝ)) :=
      AddCircle.coe_equivIoc
    have hmul_eq : (((q' : ℝ) * sm m : ℝ) : AddCircle (1 : ℝ)) = (ρ : AddCircle (1 : ℝ)) := by
      have h1 : (((q' : ℝ) * sm m : ℝ) : AddCircle (1 : ℝ)) = q' • (sm m : AddCircle (1 : ℝ)) := by
        rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
      rw [h1, hcoe_s, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, hcoe_ρ]
      have hdiff : (q' : ℝ) * ((k_step : ℝ) * β - (m : ℝ) / (q' : ℝ)) =
          (q' : ℝ) * ((k_step : ℝ) * β) + (((-(m : ℤ) : ℤ) : ℝ)) := by
        have hcz : ((-(m : ℤ) : ℤ) : ℝ) = -(m : ℝ) := by simp
        rw [hcz]; field_simp [hq'R.ne']; ring
      rw [hdiff]
      exact coe_add_int_circle _ (-(m : ℤ))
    have hz : (((q' : ℝ) * sm m - ρ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, hmul_eq, sub_self]
    obtain ⟨vm, hvm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    rw [zsmul_eq_mul, mul_one] at hvm
    exact ⟨vm, by linarith⟩
  choose vm hvm using hex_vm
  have hvm_inj : ∀ m1 ∈ Finset.range q', ∀ m2 ∈ Finset.range q', vm m1 = vm m2 → m1 = m2 := by
    intro m1 hm1 m2 hm2 heq
    rw [Finset.mem_range] at hm1 hm2
    have hs_eq : sm m1 = sm m2 := mul_left_cancel₀ hq'R.ne' (by rw [hvm m1, hvm m2, heq])
    have hcoe : (((k_step : ℝ) * β - (m1 : ℝ) / (q' : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
        (((k_step : ℝ) * β - (m2 : ℝ) / (q' : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
      have h1 : (sm m1 : AddCircle (1 : ℝ)) = (((k_step : ℝ) * β - (m1 : ℝ) / (q' : ℝ) : ℝ) : AddCircle (1 : ℝ)) :=
        AddCircle.coe_equivIoc
      have h2 : (sm m2 : AddCircle (1 : ℝ)) = (((k_step : ℝ) * β - (m2 : ℝ) / (q' : ℝ) : ℝ) : AddCircle (1 : ℝ)) :=
        AddCircle.coe_equivIoc
      rw [← h1, ← h2, hs_eq]
    have hz : ((((k_step : ℝ) * β - (m1 : ℝ) / (q' : ℝ)) -
        ((k_step : ℝ) * β - (m2 : ℝ) / (q' : ℝ)) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, hcoe, sub_self]
    obtain ⟨c, hc⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    rw [zsmul_eq_mul, mul_one] at hc
    have hdiff : ((m2 : ℤ) - (m1 : ℤ) : ℝ) = (c : ℝ) * (q' : ℝ) := by
      have hsub : ((k_step : ℝ) * β - (m1 : ℝ) / (q' : ℝ)) - ((k_step : ℝ) * β - (m2 : ℝ) / (q' : ℝ)) =
          ((m2 : ℝ) - (m1 : ℝ)) / (q' : ℝ) := by ring
      have : ((m2 : ℝ) - (m1 : ℝ)) / (q' : ℝ) = (c : ℝ) := by linarith
      push_cast; field_simp [hq'R.ne'] at this ⊢; linarith
    have hdiffZ : (m2 : ℤ) - (m1 : ℤ) = c * (q' : ℤ) := by exact_mod_cast hdiff
    have hc0 : c = 0 := by nlinarith
    rw [hc0, zero_mul] at hdiffZ
    omega
  set M0 : ℕ := Nat.floor ((q' : ℝ) * δ0)
  have hM0_le : (M0 : ℝ) ≤ (q' : ℝ) * δ0 := Nat.floor_le (by positivity)
  have hM0_gt : (q' : ℝ) * δ0 < (M0 : ℝ) + 1 := Nat.lt_floor_add_one _
  -- Split ∑ m ∈ range q', boundM m into Near vs Far
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range q') (fun m => dm m ≤ δ0)] at hgroup
  -- Near part
  have hnear_bd : ∑ m ∈ (Finset.range q').filter (fun m => dm m ≤ δ0), boundM m ≤
      (4 * (q' : ℝ) * (k_step : ℝ) / h_grid + 3) * (6 * H / (q.totient : ℝ) ^ 2) := by
    let Snear := (Finset.range q').filter (fun m => dm m ≤ δ0)
    have hsub_v : Snear.image vm ⊆ Finset.Icc (-((M0 + 1 : ℕ) : ℤ)) ((M0 + 1 : ℕ) : ℤ) := fun v hv => by
      rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
      have hdm : dm m ≤ δ0 := (Finset.mem_filter.mp hm).2
      have h1 : |(vm m : ℝ) + ρ| ≤ (q' : ℝ) * δ0 := by
        rw [← hvm m, abs_mul, abs_of_pos hq'R, hsm_abs m]
        exact mul_le_mul_of_nonneg_left hdm hq'R.le
      have h2 : |(vm m : ℝ)| < (M0 : ℝ) + 2 := by
        have htri : |(vm m : ℝ)| - |ρ| ≤ |(vm m : ℝ) + ρ| := by
          have := abs_sub_abs_le_abs_sub (vm m : ℝ) (-ρ)
          simpa [sub_neg_eq_add, abs_neg] using this
        linarith
      have h2Z : |vm m| < (M0 : ℤ) + 2 := by exact_mod_cast h2
      rw [abs_lt] at h2Z
      exact Finset.mem_Icc.mpr ⟨by push_cast; omega, by push_cast; omega⟩
    have hcard_near : (Snear.card : ℝ) ≤ 4 * (q' : ℝ) * (k_step : ℝ) / h_grid + 3 := by
      have hc1 : Snear.card = (Snear.image vm).card :=
        (Finset.card_image_of_injOn fun m1 h1 m2 h2 h =>
          hvm_inj m1 (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1
            m2 (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1 h).symm
      have hc2 : (Snear.image vm).card ≤ 2 * M0 + 3 := by
        have hle := Finset.card_le_card hsub_v
        have hIcc : (Finset.Icc (-((M0 + 1 : ℕ) : ℤ)) ((M0 + 1 : ℕ) : ℤ)).card = 2 * M0 + 3 := by
          rw [Int.card_Icc]; omega
        omega
      have hcR : (Snear.card : ℝ) ≤ 2 * (M0 : ℝ) + 3 := by exact_mod_cast (hc1 ▸ hc2)
      have h2M : 2 * (M0 : ℝ) ≤ 4 * (q' : ℝ) * (k_step : ℝ) / h_grid := by
        dsimp only [δ0] at hM0_le; linarith [show 2 * ((q' : ℝ) * (2 * (k_step : ℝ) / h_grid)) =
          4 * (q' : ℝ) * (k_step : ℝ) / h_grid by ring]
      linarith
    have hsum_eq : ∑ m ∈ Snear, boundM m = (Snear.card : ℝ) * (6 * H / (q.totient : ℝ) ^ 2) := by
      have h1 : ∑ m ∈ Snear, boundM m = ∑ _m ∈ Snear, (6 * H / (q.totient : ℝ) ^ 2) :=
        Finset.sum_congr rfl fun m hm => by dsimp only [boundM]; rw [ite_eq_left (Finset.mem_filter.mp hm).2]
      rw [h1, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_right hcard_near (by positivity)
  -- Far part: split by (vm m).natAbs ≤ M0 vs M0 < (vm m).natAbs
  have hfar_bd : ∑ m ∈ (Finset.range q').filter (fun m => ¬ dm m ≤ δ0), boundM m ≤
      5 * H / (q.totient : ℝ) ^ 2 + 80 * (k_step : ℝ) * (q' : ℝ) / (q.totient : ℝ) ^ 2 := by
    let Sfar := (Finset.range q').filter (fun m => ¬ dm m ≤ δ0)
    rw [← Finset.sum_filter_add_sum_filter_not Sfar (fun m => (vm m).natAbs ≤ M0)]
    have hfar_edge : ∑ m ∈ Sfar.filter (fun m => (vm m).natAbs ≤ M0), boundM m ≤
        5 * H / (q.totient : ℝ) ^ 2 := by
      let Sedge := Sfar.filter (fun m => (vm m).natAbs ≤ M0)
      have hsub_e : Sedge.image vm ⊆ ({(M0 : ℤ), -(M0 : ℤ)} : Finset ℤ) := fun v hv => by
        rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
        have hgt : δ0 < dm m := not_le.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
        have hle : (vm m).natAbs ≤ M0 := (Finset.mem_filter.mp hm).2
        have h1 : (q' : ℝ) * δ0 < |(vm m : ℝ) + ρ| := by
          rw [← hvm m, abs_mul, abs_of_pos hq'R, hsm_abs m]
          exact mul_lt_mul_of_pos_left hgt hq'R
        have h2 : (M0 : ℝ) < |(vm m : ℝ)| + 1 / 2 := by
          have htri := abs_add_le (vm m : ℝ) ρ
          linarith
        have h3 : (M0 : ℝ) < ((vm m).natAbs : ℝ) + 1 / 2 := by rwa [← natAbs_cast_eq_abs] at h2
        have h4 : M0 ≤ (vm m).natAbs := by
          by_contra hlt; push Not at hlt
          have hlt' : ((vm m).natAbs : ℝ) + 1 ≤ (M0 : ℝ) := by exact_mod_cast hlt
          linarith
        have heq_abs : (vm m).natAbs = M0 := le_antisymm hle h4
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hcard_e : Sedge.card ≤ 2 := by
        have hc1 : Sedge.card = (Sedge.image vm).card :=
          (Finset.card_image_of_injOn fun m1 h1 m2 h2 h =>
            hvm_inj m1 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1).1
              m2 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1).1 h).symm
        have hc2 : (Sedge.image vm).card ≤ ({(M0 : ℤ), -(M0 : ℤ)} : Finset ℤ).card :=
          Finset.card_le_card hsub_e
        have hc3 : ({(M0 : ℤ), -(M0 : ℤ)} : Finset ℤ).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        omega
      have hpt_e : ∀ m ∈ Sedge, boundM m ≤ 5 / 2 * H / (q.totient : ℝ) ^ 2 := fun m hm => by
        have hgt : δ0 < dm m := not_le.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
        dsimp only [boundM]
        rw [ite_eq_right (not_le.mpr hgt)]
        have hsq : δ0 ^ 2 ≤ (dm m) ^ 2 := pow_le_pow_left₀ hδ0_pos.le hgt.le 2
        calc (10 * (k_step : ℝ) ^ 2 / h_grid) / ((q.totient : ℝ) ^ 2 * (dm m) ^ 2)
            ≤ (10 * (k_step : ℝ) ^ 2 / h_grid) / ((q.totient : ℝ) ^ 2 * δ0 ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
          _ = 5 / 2 * h_grid / (q.totient : ℝ) ^ 2 := by
              dsimp only [δ0]; field_simp [hkR.ne', hh0.ne', hφ.ne']; ring
          _ ≤ 5 / 2 * H / (q.totient : ℝ) ^ 2 := by gcongr
      calc ∑ m ∈ Sedge, boundM m
          ≤ ∑ _m ∈ Sedge, (5 / 2 * H / (q.totient : ℝ) ^ 2) := Finset.sum_le_sum hpt_e
        _ = (Sedge.card : ℝ) * (5 / 2 * H / (q.totient : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (5 / 2 * H / (q.totient : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_e) (by positivity)
        _ = 5 * H / (q.totient : ℝ) ^ 2 := by ring
    have hfar_tail : ∑ m ∈ Sfar.filter (fun m => ¬ (vm m).natAbs ≤ M0), boundM m ≤
        80 * (k_step : ℝ) * (q' : ℝ) / (q.totient : ℝ) ^ 2 := by
      let Stail := Sfar.filter (fun m => ¬ (vm m).natAbs ≤ M0)
      have hpt_t : ∀ m ∈ Stail,
          boundM m ≤ ((40 * (k_step : ℝ) ^ 2 * (q' : ℝ) ^ 2 / h_grid) / (q.totient : ℝ) ^ 2) *
            (1 / (((vm m).natAbs : ℝ) ^ 2)) := fun m hm => by
        have hgt : δ0 < dm m := not_le.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
        have hge : M0 + 1 ≤ (vm m).natAbs := by
          have := (Finset.mem_filter.mp hm).2; omega
        have hv_ge1 : (1 : ℝ) ≤ ((vm m).natAbs : ℝ) := by exact_mod_cast (by omega : 1 ≤ (vm m).natAbs)
        dsimp only [boundM]
        rw [ite_eq_right (not_le.mpr hgt)]
        have hdm_lb : ((vm m).natAbs : ℝ) / (2 * (q' : ℝ)) ≤ dm m := by
          have h1 : (q' : ℝ) * dm m = |(vm m : ℝ) + ρ| := by
            rw [← hsm_abs m, ← abs_of_pos hq'R, ← abs_mul, hvm m]
          have htri : |(vm m : ℝ)| - |ρ| ≤ |(vm m : ℝ) + ρ| := by
            have := abs_sub_abs_le_abs_sub (vm m : ℝ) (-ρ)
            simpa [sub_neg_eq_add, abs_neg] using this
          have hcast : |(vm m : ℝ)| = ((vm m).natAbs : ℝ) := (natAbs_cast_eq_abs (vm m)).symm
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hsq := pow_le_pow_left₀ (by positivity) hdm_lb 2
        rw [div_pow, mul_pow] at hsq
        calc (10 * (k_step : ℝ) ^ 2 / h_grid) / ((q.totient : ℝ) ^ 2 * (dm m) ^ 2)
            ≤ (10 * (k_step : ℝ) ^ 2 / h_grid) /
                ((q.totient : ℝ) ^ 2 * (((vm m).natAbs : ℝ) ^ 2 / (2 ^ 2 * (q' : ℝ) ^ 2))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
          _ = ((40 * (k_step : ℝ) ^ 2 * (q' : ℝ) ^ 2 / h_grid) / (q.totient : ℝ) ^ 2) *
                (1 / (((vm m).natAbs : ℝ) ^ 2)) := by
              field_simp [hh0.ne', hφ.ne', hq'R.ne', (show ((vm m).natAbs : ℝ) ≠ 0 by linarith)]; ring
      have hsum_tail : ∑ m ∈ Stail, (1 : ℝ) / (((vm m).natAbs : ℝ) ^ 2) ≤ 4 / ((M0 + 1 : ℕ) : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Stail (fun m => 0 < vm m)]
        have hside : ∀ (T : Finset ℕ), T ⊆ Stail →
            (∀ m1 ∈ T, ∀ m2 ∈ T, (vm m1).natAbs = (vm m2).natAbs → m1 = m2) →
            ∑ m ∈ T, (1 : ℝ) / (((vm m).natAbs : ℝ) ^ 2) ≤ 2 / ((M0 + 1 : ℕ) : ℝ) := fun T hTS hTinj => by
          have hsub : T.image (fun m => (vm m).natAbs) ⊆ Finset.Icc (M0 + 1) q' := fun n hn => by
            rcases Finset.mem_image.mp hn with ⟨m, hmT, rfl⟩
            have hmS := hTS hmT
            have hge : M0 + 1 ≤ (vm m).natAbs := by have := (Finset.mem_filter.mp hmS).2; omega
            have hle : ((vm m).natAbs : ℝ) ≤ (q' : ℝ) := by
              have h1 : |(vm m : ℝ)| ≤ (q' : ℝ) * |sm m| + |ρ| := by
                have heq : (vm m : ℝ) = (q' : ℝ) * sm m - ρ := by linarith [hvm m]
                rw [heq]; exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos hq'R])
              have h2 : (q' : ℝ) * |sm m| + |ρ| ≤ (q' : ℝ) / 2 + 1 / 2 := by
                have := mul_le_mul_of_nonneg_left (hsm_le m) hq'R.le; linarith
              have h3 : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'_pos
              have h4 : ((vm m).natAbs : ℝ) = |(vm m : ℝ)| := natAbs_cast_eq_abs (vm m)
              linarith
            exact Finset.mem_Icc.mpr ⟨hge, by exact_mod_cast hle⟩
          rw [← Finset.sum_image (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) hTinj]
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
            (sum_Icc_inv_sq_le (Nat.succ_le_succ (Nat.zero_le M0)) q')
        have h1 := hside (Stail.filter (fun m => 0 < vm m)) (Finset.filter_subset _ _) fun m1 h1 m2 h2 habs => by
          have hp1 := (Finset.mem_filter.mp h1).2
          have hp2 := (Finset.mem_filter.mp h2).2
          have heq : vm m1 = vm m2 := by omega
          exact hvm_inj m1 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1
            m2 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).1 heq
        have h2 := hside (Stail.filter (fun m => ¬ 0 < vm m)) (Finset.filter_subset _ _) fun m1 h1 m2 h2 habs => by
          have hge1 : M0 + 1 ≤ (vm m1).natAbs := by
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2; omega
          have hge2 : M0 + 1 ≤ (vm m2).natAbs := by
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega
          have hn1 := (Finset.mem_filter.mp h1).2
          have hn2 := (Finset.mem_filter.mp h2).2
          have heq : vm m1 = vm m2 := by omega
          exact hvm_inj m1 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1
            m2 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).1 heq
        have h24 : (2 : ℝ) / ((M0 + 1 : ℕ) : ℝ) + 2 / ((M0 + 1 : ℕ) : ℝ) = 4 / ((M0 + 1 : ℕ) : ℝ) := by ring
        linarith
      have hM0_inv : 4 / ((M0 + 1 : ℕ) : ℝ) ≤ 2 * h_grid / ((q' : ℝ) * (k_step : ℝ)) := by
        have hgt : (q' : ℝ) * δ0 < ((M0 + 1 : ℕ) : ℝ) := by push_cast; exact hM0_gt
        calc 4 / ((M0 + 1 : ℕ) : ℝ) ≤ 4 / ((q' : ℝ) * δ0) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hgt.le
          _ = 2 * h_grid / ((q' : ℝ) * (k_step : ℝ)) := by
              dsimp only [δ0]; field_simp [hq'R.ne', hkR.ne', hh0.ne']; ring
      calc ∑ m ∈ Stail, boundM m
          ≤ ∑ m ∈ Stail, ((40 * (k_step : ℝ) ^ 2 * (q' : ℝ) ^ 2 / h_grid) / (q.totient : ℝ) ^ 2) *
              (1 / (((vm m).natAbs : ℝ) ^ 2)) := Finset.sum_le_sum hpt_t
        _ = ((40 * (k_step : ℝ) ^ 2 * (q' : ℝ) ^ 2 / h_grid) / (q.totient : ℝ) ^ 2) *
              ∑ m ∈ Stail, (1 / (((vm m).natAbs : ℝ) ^ 2)) := by rw [← Finset.mul_sum]
        _ ≤ ((40 * (k_step : ℝ) ^ 2 * (q' : ℝ) ^ 2 / h_grid) / (q.totient : ℝ) ^ 2) *
              (2 * h_grid / ((q' : ℝ) * (k_step : ℝ))) :=
            mul_le_mul_of_nonneg_left (hsum_tail.trans hM0_inv) (by positivity)
        _ = 80 * (k_step : ℝ) * (q' : ℝ) / (q.totient : ℝ) ^ 2 := by
            field_simp [hh0.ne', hφ.ne', hq'R.ne', hkR.ne']; ring
    linarith
  have hH_div_h : H / h_grid ≤ 8 := by rw [div_le_iff₀ hh0]; linarith
  have hqgR : (g : ℝ) * (q' : ℝ) = (q : ℝ) := by exact_mod_cast (mul_comm g q' ▸ hqg)
  calc ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), fA a
      ≤ (g : ℝ) * ((4 * (q' : ℝ) * (k_step : ℝ) / h_grid + 3) * (6 * H / (q.totient : ℝ) ^ 2) +
          (5 * H / (q.totient : ℝ) ^ 2 + 80 * (k_step : ℝ) * (q' : ℝ) / (q.totient : ℝ) ^ 2)) := by
        exact hgroup.trans (mul_le_mul_of_nonneg_left (add_le_add hnear_bd hfar_bd) hgR.le)
    _ = 23 * H * (g : ℝ) / (q.totient : ℝ) ^ 2 +
        (24 * (H / h_grid) + 80) * (k_step : ℝ) * ((g : ℝ) * (q' : ℝ)) / (q.totient : ℝ) ^ 2 := by ring
    _ ≤ 23 * H * (g : ℝ) / (q.totient : ℝ) ^ 2 +
        (24 * 8 + 80) * (k_step : ℝ) * (q : ℝ) / (q.totient : ℝ) ^ 2 := by
        rw [hqgR]
        have hnonneg : 0 ≤ (k_step : ℝ) * (q : ℝ) / (q.totient : ℝ) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right (by linarith : 24 * (H / h_grid) + 80 ≤ 24 * 8 + 80) hnonneg
        have hl : (24 * (H / h_grid) + 80) * (k_step : ℝ) * (q : ℝ) / (q.totient : ℝ) ^ 2 =
            (24 * (H / h_grid) + 80) * ((k_step : ℝ) * (q : ℝ) / (q.totient : ℝ) ^ 2) := by ring
        have hr : (24 * 8 + 80) * (k_step : ℝ) * (q : ℝ) / (q.totient : ℝ) ^ 2 =
            (24 * 8 + 80) * ((k_step : ℝ) * (q : ℝ) / (q.totient : ℝ) ^ 2) := by ring
        linarith
    _ = 23 * H * (g : ℝ) / (q.totient : ℝ) ^ 2 +
        272 * (k_step : ℝ) * (q : ℝ) / (q.totient : ℝ) ^ 2 := by ring

set_option maxHeartbeats 800000 in
/-- High-denominator translated grid L2 bound for `Jhigh H Q0`. -/
theorem Jhigh_translated_grid_l2 :
    ∃ C_hi : ℝ, 0 < C_hi ∧ ∀ (H : ℝ) (Q0 k_step : ℕ) (h_grid β : ℝ),
      3 ≤ H → 1 ≤ Q0 → Q0 ≤ arcQ H → 1 ≤ k_step →
      (k_step : ℝ) ≤ h_grid → H / 8 ≤ h_grid → h_grid ≤ H →
      ∑ j ∈ Finset.range k_step,
        ∫ t in -(1 / h_grid)..(1 / h_grid),
          ‖Jhigh H Q0 ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
        C_hi * H * ((Real.log (3 * H)) ^ 4 * (k_step : ℝ) ^ (1 / 64 : ℝ) / Real.sqrt (Q0 : ℝ) +
          (k_step : ℝ) * (Real.log (3 * H)) ^ 3 / H) := by
  refine ⟨184 * (4 : ℝ) ^ 256 + 2176, by positivity, ?_⟩
  intro H Q0 k_step h_grid β hH hQ0 hQ0_le hk hkh hh_lo hh_hi
  have hH0 : 0 < H := by linarith
  have hkR : (0 : ℝ) < (k_step : ℝ) := by exact_mod_cast hk
  have hQ0R : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0
  have hsmall := two_mul_arcQ_sq_lt hH
  have hQ_nn : (0 : ℝ) ≤ (arcQ H : ℝ) := Nat.cast_nonneg _
  -- Step 1: Pointwise orthogonality ‖Jhigh H Q0 x‖^2 = ∑_{i ∈ high} ‖arcTerm ... i x‖^2
  let S_hi := (majorArcIndices (arcQ H)).filter (fun i => Q0 < i.1)
  have hJhi_sq (x : AddCircle (1 : ℝ)) :
      ‖Jhigh H Q0 x‖ ^ 2 = ∑ i ∈ S_hi, ‖arcTerm H (arcQ H) (majorProfile H) i x‖ ^ 2 := by
    unfold Jhigh
    by_cases hex : ∃ i ∈ S_hi, |arcCoordinate i x| ≤ arcWidth H (arcQ H) i.1
    · obtain ⟨i, hiS, hwi⟩ := hex
      have hother : ∀ j ∈ S_hi, j ≠ i → arcTerm H (arcQ H) (majorProfile H) j x = 0 := fun j hjS hne => by
        have hnot : ¬ |arcCoordinate j x| ≤ arcWidth H (arcQ H) j.1 := fun hwj =>
          hne (unique_arc_of_equal_lifts hH0 hQ_nn hsmall
            (Finset.mem_filter.mp hjS).1 (Finset.mem_filter.mp hiS).1 hwj hwi
            ((lift_arcCoordinate j x).trans (lift_arcCoordinate i x).symm))
        exact ite_eq_right hnot
      rw [Finset.sum_eq_single_of_mem i hiS hother,
        Finset.sum_eq_single_of_mem i hiS (fun j hjS hne => by rw [hother j hjS hne, norm_zero, zero_pow two_ne_zero])]
    · push Not at hex
      have hzero : ∀ i ∈ S_hi, arcTerm H (arcQ H) (majorProfile H) i x = 0 := fun i hi =>
        ite_eq_right (not_le.mpr (hex i hi))
      rw [Finset.sum_eq_zero hzero, norm_zero, zero_pow two_ne_zero]
      symm
      exact Finset.sum_eq_zero fun i hi => by rw [hzero i hi, norm_zero, zero_pow two_ne_zero]
  -- Step 2: Swap sum over S_hi with integral and sum over j ∈ range k_step
  have hInt_term (i : ℕ × ℕ) (hi : i ∈ S_hi) (j : ℕ) :
      IntervalIntegrable (fun t : ℝ =>
        ‖arcTerm H (arcQ H) (majorProfile H) i ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2)
        volume (-(1 / h_grid)) (1 / h_grid) := by
    have hq1 : 1 ≤ i.1 := (mem_majorArcIndices.mp (Finset.mem_filter.mp hi).1).1
    have hM_cont : Continuous (fun u : ℝ => majorProfile H i.1 u) := continuous_majorProfile hH0 i.1
    have hGm : Measurable (fun x : AddCircle (1 : ℝ) => ‖arcTerm H (arcQ H) (majorProfile H) i x‖ ^ 2) := by
      unfold arcTerm
      exact ((Measurable.ite (measurableSet_le (measurable_arcCoordinate i).abs measurable_const)
        (hM_cont.measurable.comp (measurable_arcCoordinate i)) measurable_const).norm).pow_const 2
    have hm : Measurable (fun t : ℝ =>
        ‖arcTerm H (arcQ H) (majorProfile H) i ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) :=
      hGm.comp ((QuotientAddGroup.continuous_mk).measurable.comp (measurable_const.add measurable_id))
    refine (intervalIntegrable_const (c := H ^ 2 / (i.1.totient : ℝ) ^ 2)).mono_fun hm.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    unfold arcTerm; split_ifs
    · exact norm_majorProfile_sq_le_Hsq hH0 hq1 _
    · rw [norm_zero, zero_pow two_ne_zero]; positivity
  have hswap :
      ∑ j ∈ Finset.range k_step,
        ∫ t in -(1 / h_grid)..(1 / h_grid),
          ‖Jhigh H Q0 ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 =
      ∑ q ∈ Finset.Ioc Q0 (arcQ H),
        ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ∑ j ∈ Finset.range k_step,
            ∫ t in -(1 / h_grid)..(1 / h_grid),
              ‖arcTerm H (arcQ H) (majorProfile H) (q, a)
                ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
    simp_rw [hJhi_sq]
    have h1 : ∀ j ∈ Finset.range k_step,
        (∫ t in -(1 / h_grid)..(1 / h_grid),
          ∑ i ∈ S_hi, ‖arcTerm H (arcQ H) (majorProfile H) i
            ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) =
        ∑ i ∈ S_hi, ∫ t in -(1 / h_grid)..(1 / h_grid),
          ‖arcTerm H (arcQ H) (majorProfile H) i
            ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 :=
      fun j _ => intervalIntegral_finset_sum_local S_hi _ _ _ fun i hi => hInt_term i hi j
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have hsplit_S : S_hi = (Finset.Ioc Q0 (arcQ H)).biUnion
        (fun q => ((Finset.range q).filter (fun a => a.Coprime q)).image (fun a => (q, a))) := by
      ext ⟨q, a⟩
      simp only [S_hi, Finset.mem_filter, mem_majorArcIndices, Finset.mem_biUnion, Finset.mem_Ioc,
        Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hqQ, haq, hcop⟩, hqgt⟩; exact ⟨q, ⟨hqgt, hqQ⟩, a, ⟨haq, hcop⟩, rfl⟩
      · rintro ⟨q', ⟨hqgt, hqQ⟩, a', ⟨haq, hcop⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨by omega, hqQ, haq, hcop⟩, hqgt⟩
    rw [hsplit_S, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    · intro q1 _ q2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨a2, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  -- Step 3: Apply per-modulus bound and sum over q ∈ Ioc Q0 (arcQ H)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (3 * H) := by
    have h9 : Real.exp 1 ≤ 3 * H := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h9
    rwa [Real.log_exp] at this
  have htot_bd (q : ℕ) (hq : q ∈ Finset.Ioc Q0 (arcQ H)) :
      (1 : ℝ) / ((q.totient : ℝ) ^ 2) ≤ 4 * (Real.log (3 * H)) ^ 2 / ((q : ℝ) ^ 2) := by
    have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
    have hqH : (q : ℝ) ≤ H := (by exact_mod_cast (Finset.mem_Ioc.mp hq).2 : (q : ℝ) ≤ (arcQ H : ℝ)).trans (arcQ_le_N hH)
    have hrat := totient_ratio_le_two_log hq1 hH hqH
    have hsq := pow_le_pow_left₀ (by positivity) hrat 2
    rw [div_pow, mul_pow] at hsq
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have h1 := div_le_div_of_nonneg_right hsq (sq_nonneg (q : ℝ))
    have h2 : (q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 / (q : ℝ) ^ 2 = 1 / (q.totient : ℝ) ^ 2 := by
      field_simp [hqR.ne']
    rw [h2] at h1
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using h1
  -- Term 1: ∑ q ∈ Ioc Q0 (arcQ H), gcd q k_step / q^2 ≤ 2 * 4^256 * k_step^(1/64) / √Q0
  have hsum_gcd : ∑ q ∈ Finset.Ioc Q0 (arcQ H), (Nat.gcd q k_step : ℝ) / ((q : ℝ) ^ 2) ≤
      2 * (4 : ℝ) ^ 256 * (k_step : ℝ) ^ (1 / 64 : ℝ) / Real.sqrt (Q0 : ℝ) := by
    have hmap : ∀ q ∈ Finset.Ioc Q0 (arcQ H), Nat.gcd q k_step ∈ k_step.divisors := fun q _ =>
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q k_step, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    have hfiber (g : ℕ) (hg : g ∈ k_step.divisors) :
        ∑ q ∈ (Finset.Ioc Q0 (arcQ H)).filter (fun q => Nat.gcd q k_step = g),
          (Nat.gcd q k_step : ℝ) / ((q : ℝ) ^ 2) ≤
        2 * (g : ℝ) ^ (-(1 / 2 : ℝ)) / Real.sqrt (Q0 : ℝ) := by
      have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg).1 hk
      have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
      let F := (Finset.Ioc Q0 (arcQ H)).filter (fun q => Nat.gcd q k_step = g)
      have hinj : Set.InjOn (fun q : ℕ => q / g) (F : Set ℕ) := by
        intro q1 h1 q2 h2 heq
        dsimp only at heq
        have hd1 : g ∣ q1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2 ▸ Nat.gcd_dvd_left q1 k_step
        have hd2 : g ∣ q2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2 ▸ Nat.gcd_dvd_left q2 k_step
        calc q1 = g * (q1 / g) := (Nat.mul_div_cancel' hd1).symm
          _ = g * (q2 / g) := by rw [heq]
          _ = q2 := Nat.mul_div_cancel' hd2
      have hsub : F.image (fun q => q / g) ⊆ Finset.Icc (Q0 / g + 1) (arcQ H) := fun m hm => by
        rcases Finset.mem_image.mp hm with ⟨q, hqF, rfl⟩
        have hqI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hqF).1
        have hd : g ∣ q := (Finset.mem_filter.mp hqF).2 ▸ Nat.gcd_dvd_left q k_step
        have hgt : Q0 < g * (q / g) := (Nat.mul_div_cancel' hd).symm ▸ hqI.1
        have hlo : Q0 / g + 1 ≤ q / g := by
          have : Q0 / g < q / g := (Nat.div_lt_iff_lt_mul hg_pos).mpr (by rw [mul_comm]; exact hgt)
          omega
        exact Finset.mem_Icc.mpr ⟨hlo, (Nat.div_le_self q g).trans hqI.2⟩
      have hmin : (1 : ℝ) / ((Q0 / g + 1 : ℕ) : ℝ) ≤ Real.sqrt ((g : ℝ) / (Q0 : ℝ)) := by
        by_cases hle : g ≤ Q0
        · have hQg : (Q0 : ℝ) / (g : ℝ) ≤ ((Q0 / g + 1 : ℕ) : ℝ) := by
            have h1 : Q0 < (Q0 / g + 1) * g := by
              have hdiv := Nat.div_add_mod Q0 g
              have hlt := Nat.mod_lt Q0 hg_pos
              rw [add_mul, one_mul, mul_comm (Q0 / g) g]; omega
            exact (div_le_iff₀ hgR).mpr (by exact_mod_cast h1.le)
          have hrat_le1 : (g : ℝ) / (Q0 : ℝ) ≤ 1 := (div_le_one hQ0R).mpr (by exact_mod_cast hle)
          calc (1 : ℝ) / ((Q0 / g + 1 : ℕ) : ℝ) ≤ 1 / ((Q0 : ℝ) / (g : ℝ)) :=
                one_div_le_one_div_of_le (by positivity) hQg
            _ = (g : ℝ) / (Q0 : ℝ) := one_div_div _ _
            _ = Real.sqrt ((g : ℝ) / (Q0 : ℝ)) * Real.sqrt ((g : ℝ) / (Q0 : ℝ)) :=
                (Real.mul_self_sqrt (by positivity)).symm
            _ ≤ Real.sqrt ((g : ℝ) / (Q0 : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left (by simpa using Real.sqrt_le_sqrt hrat_le1) (Real.sqrt_nonneg _)
            _ = Real.sqrt ((g : ℝ) / (Q0 : ℝ)) := mul_one _
        · push Not at hle
          have h1 : (1 : ℝ) / ((Q0 / g + 1 : ℕ) : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)) (by positivity)
          have h2 : (1 : ℝ) ≤ Real.sqrt ((g : ℝ) / (Q0 : ℝ)) := by
            have : (1 : ℝ) ≤ (g : ℝ) / (Q0 : ℝ) := (one_le_div hQ0R).mpr (by exact_mod_cast hle.le)
            simpa using Real.sqrt_le_sqrt this
          exact h1.trans h2
      have hrew_sum : ∑ q ∈ F, (Nat.gcd q k_step : ℝ) / ((q : ℝ) ^ 2) =
          (1 / (g : ℝ)) * ∑ m ∈ F.image (fun q => q / g), (1 : ℝ) / ((m : ℝ) ^ 2) := by
        rw [Finset.sum_image (fun x hx y hy h => hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) h),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hqF => ?_
        have hgcd : Nat.gcd q k_step = g := (Finset.mem_filter.mp hqF).2
        have hd : g ∣ q := hgcd ▸ Nat.gcd_dvd_left q k_step
        have hq_eq : (q : ℝ) = (g : ℝ) * ((q / g : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hd).symm
        rw [hgcd, hq_eq, mul_pow]
        have hm_pos : (0 : ℝ) < ((q / g : ℕ) : ℝ) := by
          have hq_pos : 0 < q := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hqF).1).1; omega
          exact_mod_cast Nat.pos_of_ne_zero fun hm0 => by
            have : q = g * (q / g) := (Nat.mul_div_cancel' hd).symm
            rw [hm0, mul_zero] at this; omega
        field_simp [hgR.ne', hm_pos.ne']
      rw [hrew_sum]
      calc (1 / (g : ℝ)) * ∑ m ∈ F.image (fun q => q / g), (1 : ℝ) / ((m : ℝ) ^ 2)
          ≤ (1 / (g : ℝ)) * ∑ m ∈ Finset.Icc (Q0 / g + 1) (arcQ H), (1 : ℝ) / ((m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by positivity)
        _ ≤ (1 / (g : ℝ)) * (2 / ((Q0 / g + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le (Nat.succ_le_succ (Nat.zero_le _)) (arcQ H)) (by positivity)
        _ = (2 / (g : ℝ)) * (1 / ((Q0 / g + 1 : ℕ) : ℝ)) := by ring
        _ ≤ (2 / (g : ℝ)) * Real.sqrt ((g : ℝ) / (Q0 : ℝ)) :=
            mul_le_mul_of_nonneg_left hmin (by positivity)
        _ = 2 * (g : ℝ) ^ (-(1 / 2 : ℝ)) / Real.sqrt (Q0 : ℝ) := by
            rw [Real.sqrt_div hgR.le, Real.rpow_neg hgR.le, ← Real.sqrt_eq_rpow]
            have hsq : (g : ℝ) = Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) := (Real.mul_self_sqrt hgR.le).symm
            have hs_ne : Real.sqrt (g : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hgR).ne'
            have hsq_ne : Real.sqrt (Q0 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hQ0R).ne'
            conv_lhs => rw [hsq]
            field_simp [hs_ne, hsq_ne]
            exact Real.sqrt_sq (Real.sqrt_nonneg _)
    calc ∑ g ∈ k_step.divisors, ∑ q ∈ (Finset.Ioc Q0 (arcQ H)).filter (fun q => Nat.gcd q k_step = g),
            (Nat.gcd q k_step : ℝ) / ((q : ℝ) ^ 2)
        ≤ ∑ g ∈ k_step.divisors, 2 * (g : ℝ) ^ (-(1 / 2 : ℝ)) / Real.sqrt (Q0 : ℝ) :=
          Finset.sum_le_sum hfiber
      _ = (2 / Real.sqrt (Q0 : ℝ)) * ∑ g ∈ k_step.divisors, (g : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (2 / Real.sqrt (Q0 : ℝ)) * ((4 : ℝ) ^ 256 * (k_step : ℝ) ^ (1 / 64 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_divisors_rpow_neg_half_le hk) (by positivity)
      _ = 2 * (4 : ℝ) ^ 256 * (k_step : ℝ) ^ (1 / 64 : ℝ) / Real.sqrt (Q0 : ℝ) := by ring
  -- Term 2: ∑ q ∈ Ioc Q0 (arcQ H), 1 / q ≤ 2 * log (3 * H)
  have hsum_inv : ∑ q ∈ Finset.Ioc Q0 (arcQ H), (1 : ℝ) / (q : ℝ) ≤ 2 * Real.log (3 * H) := by
    have hsub : Finset.Ioc Q0 (arcQ H) ⊆ Finset.Icc 1 (arcQ H) := fun q hq =>
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hq).1; omega, (Finset.mem_Ioc.mp hq).2⟩
    have hQge1 : 1 ≤ arcQ H := arcQ_ge_one hH
    have hlog_Q : Real.log (arcQ H : ℝ) ≤ Real.log (3 * H) :=
      Real.log_le_log (by exact_mod_cast hQge1) ((arcQ_le_N hH).trans (by linarith))
    calc ∑ q ∈ Finset.Ioc Q0 (arcQ H), (1 : ℝ) / (q : ℝ)
        ≤ ∑ q ∈ Finset.Icc 1 (arcQ H), (1 : ℝ) / (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 1 + Real.log (arcQ H : ℝ) := sum_Icc_inv_le hQge1
      _ ≤ 2 * Real.log (3 * H) := by linarith
  -- Final assembly
  rw [hswap]
  have hlog2_le4 : (Real.log (3 * H)) ^ 2 ≤ (Real.log (3 * H)) ^ 4 := by
    have hsq : (1 : ℝ) ≤ (Real.log (3 * H)) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Real.log (3 * H))]
  calc ∑ q ∈ Finset.Ioc Q0 (arcQ H),
        ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          ∑ j ∈ Finset.range k_step,
            ∫ t in -(1 / h_grid)..(1 / h_grid),
              ‖arcTerm H (arcQ H) (majorProfile H) (q, a)
                ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2
      ≤ ∑ q ∈ Finset.Ioc Q0 (arcQ H),
          (23 * H * (Nat.gcd q k_step : ℝ) / (q.totient : ℝ) ^ 2 +
            272 * (k_step : ℝ) * (q : ℝ) / (q.totient : ℝ) ^ 2) :=
        Finset.sum_le_sum fun q hq =>
          sum_a_grid_integral_le hH hk hkh hh_lo hh_hi β (by have := (Finset.mem_Ioc.mp hq).1; omega)
            (Finset.mem_Ioc.mp hq).2
    _ = 23 * H * (∑ q ∈ Finset.Ioc Q0 (arcQ H), (Nat.gcd q k_step : ℝ) * (1 / (q.totient : ℝ) ^ 2)) +
        272 * (k_step : ℝ) * (∑ q ∈ Finset.Ioc Q0 (arcQ H), (q : ℝ) * (1 / (q.totient : ℝ) ^ 2)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 23 * H * (∑ q ∈ Finset.Ioc Q0 (arcQ H),
          (Nat.gcd q k_step : ℝ) * (4 * (Real.log (3 * H)) ^ 2 / (q : ℝ) ^ 2)) +
        272 * (k_step : ℝ) * (∑ q ∈ Finset.Ioc Q0 (arcQ H),
          (q : ℝ) * (4 * (Real.log (3 * H)) ^ 2 / (q : ℝ) ^ 2)) := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq =>
            mul_le_mul_of_nonneg_left (htot_bd q hq) (Nat.cast_nonneg _)) (by positivity))
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq =>
            mul_le_mul_of_nonneg_left (htot_bd q hq) (Nat.cast_nonneg _)) (by positivity))
    _ = 92 * H * (Real.log (3 * H)) ^ 2 *
          (∑ q ∈ Finset.Ioc Q0 (arcQ H), (Nat.gcd q k_step : ℝ) / (q : ℝ) ^ 2) +
        1088 * (k_step : ℝ) * (Real.log (3 * H)) ^ 2 *
          (∑ q ∈ Finset.Ioc Q0 (arcQ H), (1 : ℝ) / (q : ℝ)) := by
        congr 1
        · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q hq => ?_
          have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by have := (Finset.mem_Ioc.mp hq).1; omega)
          field_simp [hqR]; ring
    _ ≤ 92 * H * (Real.log (3 * H)) ^ 2 *
          (2 * (4 : ℝ) ^ 256 * (k_step : ℝ) ^ (1 / 64 : ℝ) / Real.sqrt (Q0 : ℝ)) +
        1088 * (k_step : ℝ) * (Real.log (3 * H)) ^ 2 * (2 * Real.log (3 * H)) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hsum_gcd (by positivity))
          (mul_le_mul_of_nonneg_left hsum_inv (by positivity))
    _ ≤ 184 * (4 : ℝ) ^ 256 * H * ((Real.log (3 * H)) ^ 4 * (k_step : ℝ) ^ (1 / 64 : ℝ) / Real.sqrt (Q0 : ℝ)) +
        2176 * H * ((k_step : ℝ) * (Real.log (3 * H)) ^ 3 / H) := by
        refine add_le_add ?_ ?_
        · have hfac : 0 ≤ 184 * (4 : ℝ) ^ 256 * H * ((k_step : ℝ) ^ (1 / 64 : ℝ) / Real.sqrt (Q0 : ℝ)) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hlog2_le4 hfac
          have hl : 92 * H * (Real.log (3 * H)) ^ 2 *
              (2 * (4 : ℝ) ^ 256 * (k_step : ℝ) ^ (1 / 64 : ℝ) / Real.sqrt (Q0 : ℝ)) =
              184 * (4 : ℝ) ^ 256 * H * ((k_step : ℝ) ^ (1 / 64 : ℝ) / Real.sqrt (Q0 : ℝ)) * (Real.log (3 * H)) ^ 2 := by ring
          have hr : 184 * (4 : ℝ) ^ 256 * H * ((Real.log (3 * H)) ^ 4 * (k_step : ℝ) ^ (1 / 64 : ℝ) / Real.sqrt (Q0 : ℝ)) =
              184 * (4 : ℝ) ^ 256 * H * ((k_step : ℝ) ^ (1 / 64 : ℝ) / Real.sqrt (Q0 : ℝ)) * (Real.log (3 * H)) ^ 4 := by ring
          linarith
        · have heq : 2176 * H * ((k_step : ℝ) * (Real.log (3 * H)) ^ 3 / H) =
              1088 * (k_step : ℝ) * (Real.log (3 * H)) ^ 2 * (2 * Real.log (3 * H)) := by
            field_simp [hH0.ne']; ring
          exact le_of_eq heq.symm
    _ ≤ (184 * (4 : ℝ) ^ 256 + 2176) * H *
          ((Real.log (3 * H)) ^ 4 * (k_step : ℝ) ^ (1 / 64 : ℝ) / Real.sqrt (Q0 : ℝ) +
            (k_step : ℝ) * (Real.log (3 * H)) ^ 3 / H) := by
        have h1 : 0 ≤ H * ((Real.log (3 * H)) ^ 4 * (k_step : ℝ) ^ (1 / 64 : ℝ) / Real.sqrt (Q0 : ℝ)) := by positivity
        have h2 : 0 ≤ H * ((k_step : ℝ) * (Real.log (3 * H)) ^ 3 / H) := by positivity
        nlinarith

end
end KcDeviationSpcV2
