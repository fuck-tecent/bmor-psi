import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.BohrAndFourierComplexityAux
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelSieve

/-!
# Analytic Scale Thresholds, Divisor Second Moment, and Rough-Model Shift
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real

noncomputable section

lemma exists_large_H_log {c C η : ℝ} (hc : 0 < c) (hC : 0 < C) (hη : 0 < η) (K : ℕ) :
    ∃ H₀ : ℕ, 16 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      C * (Real.log (H : ℝ)) ^ K * Real.exp (-c * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ)) ≤ η ∧
      C * (Real.log (H : ℝ)) ^ K ≤ Real.sqrt (H : ℝ) := by
  let m : ℕ := 10 * K + 1
  let y₀ : ℝ := max 1 (C * (m.factorial : ℝ) / (η * c ^ m) + 1)
  let L₁ : ℝ := max (y₀ ^ 10) (C * (2 : ℝ) ^ (K + 1) * ((K + 1).factorial : ℝ) + 1)
  let H₀ : ℕ := max 16 (⌈Real.exp L₁⌉₊ + 1)
  refine ⟨H₀, le_max_left _ _, fun H hH => ?_⟩
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by have := le_trans (le_max_left _ _) hH; omega)
  have hL : L₁ ≤ Real.log (H : ℝ) := by
    have h1 : Real.exp L₁ ≤ (H : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le (le_trans (le_max_right _ _) hH)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  set L := Real.log (H : ℝ)
  have hy₀_pos : 0 < y₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hLpos : 0 < L := lt_of_lt_of_le (pow_pos hy₀_pos 10) ((le_max_left _ _).trans hL)
  constructor
  · set y : ℝ := L ^ (1 / 10 : ℝ)
    have hy_ge : y₀ ≤ y := by
      have h1 := Real.rpow_le_rpow (pow_nonneg hy₀_pos.le 10) ((le_max_left _ _).trans hL) (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy₀_pos.le] at h1
      have h10 : ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 := by norm_num
      rw [h10, Real.rpow_one] at h1; exact h1
    have hy_pos : 0 < y := lt_of_lt_of_le hy₀_pos hy_ge
    have hLK : L ^ K = y ^ (10 * K) := by
      rw [show L = y ^ (10 : ℕ) by dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num, ← pow_mul]
    have hexp_lb := Real.pow_div_factorial_le_exp (c * y) (mul_nonneg hc.le hy_pos.le) m
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h1 : y ^ (10 * K) * Real.exp (-c * y) ≤ (m.factorial : ℝ) / (c ^ m * y) := by
      rw [show -c * y = -(c * y) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      have h2 := (div_le_iff₀ hfac_pos).mp hexp_lb
      have h3 : y ^ (10 * K) * (c ^ m * y) = (c * y) ^ m := by dsimp [m]; rw [mul_pow, pow_succ]; ring
      rw [h3, mul_comm (m.factorial : ℝ)]; exact h2
    have h2 : C * ((m.factorial : ℝ) / (c ^ m * y)) ≤ η := by
      have hge : C * (m.factorial : ℝ) / (η * c ^ m) ≤ y :=
        (by linarith : _ ≤ C * (m.factorial : ℝ) / (η * c ^ m) + 1).trans ((le_max_right _ _).trans hy_ge)
      have hmul := (div_le_iff₀ (by positivity : 0 < η * c ^ m)).mp hge
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
    rw [hLK, mul_assoc]; exact (mul_le_mul_of_nonneg_left h1 hC.le).trans h2
  · have hsqrt : Real.sqrt (H : ℝ) = Real.exp (L / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hHpos]; congr 1; ring
    rw [hsqrt]
    have hfac_pos : (0 : ℝ) < ((K + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hLbig : C * (2 : ℝ) ^ (K + 1) * ((K + 1).factorial : ℝ) ≤ L :=
      (by linarith : _ ≤ C * (2 : ℝ) ^ (K + 1) * ((K + 1).factorial : ℝ) + 1).trans ((le_max_right _ _).trans hL)
    calc C * L ^ K ≤ (L / ((2 : ℝ) ^ (K + 1) * ((K + 1).factorial : ℝ))) * L ^ K :=
          mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr (by linarith)) (pow_nonneg hLpos.le K)
      _ = (L / 2) ^ (K + 1) / ((K + 1).factorial : ℝ) := by
          rw [div_pow, pow_succ']; field_simp [hfac_pos.ne']; ring
      _ ≤ Real.exp (L / 2) := Real.pow_div_factorial_le_exp (L / 2) (by positivity) (K + 1)

lemma primorial_div_totient_le {Q : ℕ} (hQ : 2 ≤ Q) :
    ((primorial Q : ℝ) / (Nat.totient (primorial Q) : ℝ)) ≤ Real.exp 8 * (Real.log (Q : ℝ)) ^ 3 :=
  prod_primes_div_totient_le hQ fun _ hp => ⟨(mem_filter.mp hp).2, (mem_Icc.mp (mem_filter.mp hp).1).2⟩

lemma lambdaQ_roughQ_le_exp8_log3 {N : ℕ} (hN : 16 ≤ N) (n : ℕ) :
    lambdaQ (roughQ N) n ≤ Real.exp 8 * (Real.log (N : ℝ)) ^ 3 := by
  unfold lambdaQ; split_ifs
  · have hQ2 : 2 ≤ roughQ N := roughQ_ge_two hN
    have hM := primorial_div_totient_le hQ2
    have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      have h4N : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
      have h1 := Real.log_le_log (Real.exp_pos 1) (exp_one_le_four.trans h4N)
      rwa [Real.log_exp] at h1
    have hlogQ : Real.log (roughQ N : ℝ) ≤ Real.log (N : ℝ) := by
      have h1 : Real.log (roughQ N : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 10 : ℝ) := by
        have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < roughQ N))
          (Nat.floor_le (Real.exp_pos _).le : (roughQ N : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 10 : ℝ)))
        rwa [Real.log_exp] at h
      have h2 := Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num : (1 / 10 : ℝ) ≤ 1)
      rw [Real.rpow_one] at h2; exact h1.trans h2
    exact hM.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ roughQ N))) hlogQ 3) (Real.exp_pos 8).le)
  · positivity

private lemma sum_filter_dvd_eq {X d : ℕ} (hd : 1 ≤ d) (f : ℕ → ℝ) :
    ∑ v ∈ (Icc 1 X).filter (fun v => d ∣ v), f v = ∑ m ∈ Icc 1 (X / d), f (d * m) :=
  Finset.sum_nbij (fun v => v / d)
    (fun v hv => by
      rcases mem_filter.mp hv with ⟨hvI, hdv⟩
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hvI).1 hdv) hd,
        Nat.div_le_div_right (mem_Icc.mp hvI).2⟩)
    (fun v₁ hv₁ v₂ hv₂ hEq => by
      dsimp only at hEq
      rw [← Nat.mul_div_cancel' (mem_filter.mp hv₁).2, ← Nat.mul_div_cancel' (mem_filter.mp hv₂).2, hEq])
    (fun m hm => ⟨d * m, mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Icc.mp hm).1; nlinarith,
      by have := (Nat.le_div_iff_mul_le hd).mp (mem_Icc.mp hm).2; linarith [mul_comm d m]⟩,
      dvd_mul_right d m⟩, Nat.mul_div_cancel_left m hd⟩)
    (fun v hv => by rw [Nat.mul_div_cancel' (mem_filter.mp hv).2])

private lemma card_divisors_mul_le {d m : ℕ} (hd : d ≠ 0) (hm : m ≠ 0) :
    (d * m).divisors.card ≤ d.divisors.card * m.divisors.card := by
  have hsub : (d * m).divisors ⊆ (d.divisors ×ˢ m.divisors).image (fun p => p.1 * p.2) := by
    intro e he
    have he_dvd : e ∣ d * m := (Nat.mem_divisors.mp he).1
    set a := Nat.gcd e d
    have ha_pos : 0 < a := Nat.gcd_pos_of_pos_right e (Nat.pos_of_ne_zero hd)
    have hab : a * (e / a) = e := Nat.mul_div_cancel' (Nat.gcd_dvd_left e d)
    have hbm : e / a ∣ m := (Nat.coprime_div_gcd_div_gcd ha_pos).dvd_of_dvd_mul_left (by
      obtain ⟨c, hc⟩ := he_dvd
      refine ⟨c, (Nat.eq_of_mul_eq_mul_left ha_pos ?_).symm⟩
      calc a * (e / a * c) = (a * (e / a)) * c := by ring
        _ = d * m := by rw [hab, ← hc]
        _ = a * (d / a * m) := by rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right e d)])
    exact mem_image.mpr ⟨(a, e / a),
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right e d, hd⟩,
        Nat.mem_divisors.mpr ⟨hbm, hm⟩⟩, hab⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_product _ _))

private lemma sum_card_divisors_le {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ m ∈ Icc 1 Y, (m.divisors.card : ℝ) ≤ (Y : ℝ) * (1 + Real.log (Y : ℝ)) := by
  have hswap : ∑ m ∈ Icc 1 Y, (m.divisors.card : ℝ) = ∑ a ∈ Icc 1 Y, ((Y / a : ℕ) : ℝ) := by
    have h1 : ∀ m ∈ Icc 1 Y, (m.divisors.card : ℝ) = ∑ a ∈ Icc 1 Y, if a ∣ m then (1 : ℝ) else 0 :=
      fun m hm => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast congrArg Finset.card (by
          ext a; simp only [Nat.mem_divisors, mem_filter, mem_Icc]
          exact ⟨fun ⟨hd, h0⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h0),
            (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd).trans (mem_Icc.mp hm).2⟩, hd⟩,
            fun ⟨_, hd⟩ => ⟨hd, by have := (mem_Icc.mp hm).1; omega⟩⟩)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_filter, sum_filter_dvd_eq (mem_Icc.mp ha).1]; simp
  rw [hswap]
  calc _ ≤ ∑ a ∈ Icc 1 Y, (Y : ℝ) * ((1 : ℝ) / (a : ℝ)) := Finset.sum_le_sum fun a ha => by
        rw [mul_one_div, le_div_iff₀ (Nat.cast_pos.mpr (mem_Icc.mp ha).1)]
        exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le Y a)
    _ = (Y : ℝ) * ∑ a ∈ Icc 1 Y, (1 : ℝ) / (a : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ (Y : ℝ) * (1 + Real.log (Y : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_le_one_add_log hY) (Nat.cast_nonneg Y)

lemma sum_card_divisors_sq_le {X : ℕ} (hX : 1 ≤ X) :
    ∑ v ∈ Icc 1 X, (v.divisors.card : ℝ) ^ 2 ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3 := by
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hdiv_filter : ∀ (f : ℕ → ℝ), ∑ v ∈ Icc 1 X, (v.divisors.card : ℝ) * f v =
      ∑ d ∈ Icc 1 X, ∑ m ∈ Icc 1 (X / d), f (d * m) := fun f => by
    have h1 : ∀ v ∈ Icc 1 X, (v.divisors.card : ℝ) * f v = ∑ d ∈ Icc 1 X, if d ∣ v then f v else 0 :=
      fun v hv => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        refine congrArg (· * f v) ?_
        exact_mod_cast congrArg Finset.card (by
          ext d; simp only [Nat.mem_divisors, mem_filter, mem_Icc]
          exact ⟨fun ⟨hd, h0⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h0),
            (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd).trans (mem_Icc.mp hv).2⟩, hd⟩,
            fun ⟨_, hd⟩ => ⟨hd, by have := (mem_Icc.mp hv).1; omega⟩⟩)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun d hd => by rw [← Finset.sum_filter, sum_filter_dvd_eq (mem_Icc.mp hd).1]
  have hsum_div : ∑ d ∈ Icc 1 X, (d.divisors.card : ℝ) / (d : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 2 := by
    simp_rw [div_eq_mul_inv]
    rw [hdiv_filter (fun d => (d : ℝ)⁻¹)]
    calc _ = ∑ a ∈ Icc 1 X, (1 / (a : ℝ)) * ∑ b ∈ Icc 1 (X / a), (1 / (b : ℝ)) :=
          Finset.sum_congr rfl fun a _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by push_cast; ring
      _ ≤ ∑ a ∈ Icc 1 X, (1 / (a : ℝ)) * ∑ b ∈ Icc 1 X, (1 / (b : ℝ)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self X a))
              fun _ _ _ => by positivity) (by positivity)
      _ = (∑ a ∈ Icc 1 X, (1 : ℝ) / (a : ℝ)) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ (1 + Real.log (X : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (sum_inv_le_one_add_log hX) 2
  have hsq : ∑ v ∈ Icc 1 X, (v.divisors.card : ℝ) ^ 2 =
      ∑ d ∈ Icc 1 X, ∑ m ∈ Icc 1 (X / d), ((d * m).divisors.card : ℝ) := by
    simpa [sq] using hdiv_filter (fun v => (v.divisors.card : ℝ))
  rw [hsq]
  calc _ ≤ ∑ d ∈ Icc 1 X, (X : ℝ) * (1 + Real.log (X : ℝ)) * ((d.divisors.card : ℝ) / (d : ℝ)) :=
        Finset.sum_le_sum fun d hd => by
          have hdI := mem_Icc.mp hd; have hXd1 : 1 ≤ X / d := Nat.div_pos hdI.2 (by omega)
          have hdiv_le : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ (Nat.cast_pos.mpr hdI.1)]
            exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le X d)
          have hlog_le : Real.log ((X / d : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr hXd1) (by exact_mod_cast Nat.div_le_self X d)
          calc _ ≤ (d.divisors.card : ℝ) * ∑ m ∈ Icc 1 (X / d), (m.divisors.card : ℝ) := by
                rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m hm => by
                  exact_mod_cast card_divisors_mul_le (by omega) (by have := (mem_Icc.mp hm).1; omega)
            _ ≤ (d.divisors.card : ℝ) * (((X / d : ℕ) : ℝ) * (1 + Real.log ((X / d : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left (sum_card_divisors_le hXd1) (Nat.cast_nonneg _)
            _ ≤ (d.divisors.card : ℝ) * (((X : ℝ) / (d : ℝ)) * (1 + Real.log (X : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hdiv_le (by linarith) (by positivity) (by positivity))
                  (Nat.cast_nonneg _)
            _ = _ := by ring
    _ = (X : ℝ) * (1 + Real.log (X : ℝ)) * ∑ d ∈ Icc 1 X, (d.divisors.card : ℝ) / (d : ℝ) :=
        (Finset.mul_sum ..).symm
    _ ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_div (by positivity)
    _ = (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3 := by ring

private lemma abs_lambdaQ_sub_le {Q₁ Q₂ : ℕ} (hQ : Q₁ ≤ Q₂) (n : ℕ) :
    let S₁₂ := (Ioc Q₁ Q₂).filter Nat.Prime
    let M₁ : ℝ := (primorial Q₁ : ℝ) / (Nat.totient (primorial Q₁) : ℝ)
    let M₁₂ : ℝ := (primorialIoc Q₁ Q₂ : ℝ) / (Nat.totient (primorialIoc Q₁ Q₂) : ℝ)
    |lambdaQ Q₁ n - lambdaQ Q₂ n| ≤
      (M₁₂ - 1) * M₁ + M₁ * ∑ p ∈ S₁₂, if p ∣ n then (1 : ℝ) else 0 := by
  intro S₁₂ M₁ M₁₂
  have hS₁₂p : ∀ p ∈ S₁₂, p.Prime := fun _ hp => (mem_filter.mp hp).2
  have hM₁_nn : 0 ≤ M₁ := by dsimp [M₁]; positivity
  have hM₁₂_ge1 : 1 ≤ M₁₂ := prod_primes_div_totient_ge_one hS₁₂p
  have hsplit := primorial_eq_mul_primorialIoc hQ
  have hM₂_eq : (primorial Q₂ : ℝ) / (Nat.totient (primorial Q₂) : ℝ) = M₁ * M₁₂ := by
    dsimp only [M₁, M₁₂]
    rw [hsplit, Nat.totient_mul (coprime_primorial_primorialIoc Q₁ Q₂)]; push_cast; ring
  have hsum_nn : 0 ≤ M₁ * ∑ p ∈ S₁₂, if p ∣ n then (1 : ℝ) else 0 :=
    mul_nonneg hM₁_nn (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  unfold lambdaQ
  by_cases h1 : Nat.Coprime n (primorial Q₁)
  · by_cases h12 : Nat.Coprime n (primorialIoc Q₁ Q₂)
    · have h2 : Nat.Coprime n (primorial Q₂) := by rw [hsplit]; exact h1.mul_right h12
      rw [ite_eq_left h1, ite_eq_left h2, hM₂_eq, show M₁ - M₁ * M₁₂ = -((M₁₂ - 1) * M₁) by ring,
        abs_neg, abs_of_nonneg (mul_nonneg (by linarith) hM₁_nn)]
      linarith only [hsum_nn]
    · have h2 : ¬ Nat.Coprime n (primorial Q₂) := fun hc => h12 ((Nat.coprime_mul_iff_right.mp (hsplit ▸ hc)).2)
      rw [ite_eq_left h1, ite_eq_right h2, sub_zero, abs_of_nonneg hM₁_nn]
      obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr fun he => h12 ((coprime_prod_primes_iff hS₁₂p n).mpr he)
      have hge1 : (1 : ℝ) ≤ ∑ p ∈ S₁₂, if p ∣ n then (1 : ℝ) else 0 := by
        have hs := Finset.single_le_sum (f := fun p => if p ∣ n then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (mem_filter.mp hp₀).1
        rwa [ite_eq_left (mem_filter.mp hp₀).2] at hs
      have h1' := le_mul_of_one_le_right hM₁_nn hge1
      have h2' : 0 ≤ (M₁₂ - 1) * M₁ := mul_nonneg (by linarith only [hM₁₂_ge1]) hM₁_nn
      linarith only [h1', h2']
  · have h2 : ¬ Nat.Coprime n (primorial Q₂) := fun hc => h1 ((Nat.coprime_mul_iff_right.mp (hsplit ▸ hc)).1)
    rw [ite_eq_right h1, ite_eq_right h2, sub_self, abs_zero]
    exact add_nonneg (mul_nonneg (by linarith only [hM₁₂_ge1]) hM₁_nn) hsum_nn

set_option maxHeartbeats 600000 in
lemma lambdaQ_roughQ_shift_l1_le {w : ℕ} (hw : 2 ≤ w) {η : ℝ} (hη : 0 < η) :
    ∃ H₀ : ℕ, 16 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H → ∀ b : ℕ, b < primorial w → Nat.Coprime b (primorial w) →
      (H : ℝ)⁻¹ * ∑ h ∈ Icc 1 H,
        |lambdaQ (roughQ H) (primorial w * h + b) -
         lambdaQ (roughQ (primorial w * H + b)) (primorial w * h + b)| ≤ η := by
  set W := primorial w
  have hW2 : 2 ≤ W := Nat.le_of_dvd (primorial_pos w) (Finset.dvd_prod_of_mem _
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hw⟩, Nat.prime_two⟩))
  have hlog2W_pos : 0 < Real.log ((2 * W : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * W))
  let C_big : ℝ := max (40 * Real.exp 8 / η) (max (80 : ℝ) (2 * (W : ℝ)))
  obtain ⟨H_e, _, hHe⟩ := exists_large_H_log (c := 1) (C := C_big) (η := min (1 / 4) (η / 2))
    (by norm_num) (by positivity) (lt_min (by norm_num) (half_pos hη)) 1
  let L₀ : ℝ := max 16 ((max (16 * Real.log ((2 * W : ℕ) : ℝ)) (40 * Real.exp 8 * Real.log ((2 * W : ℕ) : ℝ) / η)) ^ 2)
  let H₀ : ℕ := max (max 16 H_e) (⌈Real.exp L₀⌉₊ + 1)
  refine ⟨H₀, le_trans (le_max_left _ _) (le_max_left _ _), fun H hH b hb _ => ?_⟩
  have hH16 : 16 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hHL : L₀ ≤ Real.log (H : ℝ) := by
    have h1 : Real.exp L₀ ≤ (H : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le (le_trans (le_max_right _ _) hH)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  set L := Real.log (H : ℝ)
  have hL16 : (16 : ℝ) ≤ L := (le_max_left _ _).trans hHL
  have hLpos : 0 < L := by linarith
  have hL_half : max (16 * Real.log ((2 * W : ℕ) : ℝ)) (40 * Real.exp 8 * Real.log ((2 * W : ℕ) : ℝ) / η) ≤
      L ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact (Real.le_sqrt (by positivity) hLpos.le).mpr ((le_max_right _ _).trans hHL)
  have hHe_pair := hHe H (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hH))
  rw [pow_one, neg_one_mul] at hHe_pair
  set N := W * H + b; set Q₁ := roughQ H; set Q₂ := roughQ N
  have hQ₁2 : 2 ≤ Q₁ := roughQ_ge_two hH16
  have hQ₁_pos : (0 : ℝ) < (Q₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ₁le₂ : Q₁ ≤ Q₂ := Nat.floor_mono (Real.exp_le_exp.mpr (Real.rpow_le_rpow hLpos.le
    (Real.log_le_log hHpos (by exact_mod_cast (by dsimp [N]; nlinarith : H ≤ N))) (by norm_num)))
  have hQ₁_ge : (1 / 2 : ℝ) * Real.exp (L ^ (1 / 10 : ℝ)) ≤ (Q₁ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp (L ^ (1 / 10 : ℝ)))
    have h2 : (2 : ℝ) ≤ Real.exp (L ^ (1 / 10 : ℝ)) :=
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
        (Real.exp_le_exp.mpr (Real.one_le_rpow (by linarith) (by norm_num)))
    change Real.exp (L ^ (1 / 10 : ℝ)) < (Q₁ : ℝ) + 1 at hlt; linarith
  have hCbig_L : C_big * L * Real.exp (-(L ^ (1 / 10 : ℝ))) ≤ min (1 / 4) (η / 2) := hHe_pair.1
  have h4Q1 : 4 / (Q₁ : ℝ) ≤ 1 / 4 := by
    have h1 : 80 * Real.exp (-(L ^ (1 / 10 : ℝ))) ≤ 1 / 4 := by
      have h80 : (80 : ℝ) ≤ C_big * L := by
        have : (80 : ℝ) ≤ C_big := (le_max_left _ _).trans (le_max_right _ _)
        nlinarith
      exact (mul_le_mul_of_nonneg_right h80 (Real.exp_pos _).le).trans (hCbig_L.trans (min_le_left _ _))
    rw [Real.exp_neg] at h1
    have h2 : 80 ≤ (1 / 4 : ℝ) * Real.exp (L ^ (1 / 10 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (L ^ (1 / 10 : ℝ))).le
      rwa [mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one] at hm
    rw [div_le_iff₀ hQ₁_pos]; linarith
  have hQ₁_geW : W ≤ Q₁ := by
    have hWle : 2 * (W : ℝ) ≤ C_big * L := by
      have : 2 * (W : ℝ) ≤ C_big := (le_max_right _ _).trans (le_max_right _ _)
      nlinarith
    have h1 : 2 * (W : ℝ) * Real.exp (-(L ^ (1 / 10 : ℝ))) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hWle (Real.exp_pos _).le).trans (hCbig_L.trans ((min_le_left _ _).trans (by norm_num)))
    rw [Real.exp_neg] at h1
    have h2 : 2 * (W : ℝ) ≤ Real.exp (L ^ (1 / 10 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (L ^ (1 / 10 : ℝ))).le
      rwa [mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one, one_mul] at hm
    exact_mod_cast (by linarith : (W : ℝ) ≤ (Q₁ : ℝ))
  set Δ : ℝ := Real.log ((2 * W : ℕ) : ℝ) * L ^ (-(9 / 10 : ℝ))
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hL59 : L ^ (1 / 2 : ℝ) ≤ L ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hΔ_small : Δ ≤ 1 / 16 := by
    have h1 : 16 * Real.log ((2 * W : ℕ) : ℝ) ≤ L ^ (9 / 10 : ℝ) := ((le_max_left _ _).trans hL_half).trans hL59
    dsimp only [Δ]; rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hLpos _)]; linarith
  have hlogN_pow : (Real.log (N : ℝ)) ^ (1 / 10 : ℝ) ≤ L ^ (1 / 10 : ℝ) + Δ := by
    have hN2WH : (N : ℝ) ≤ ((2 * W : ℕ) : ℝ) * (H : ℝ) := by
      dsimp [N]; push_cast; have : (b : ℝ) ≤ (W : ℝ) := by exact_mod_cast hb.le
      nlinarith [show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast (by omega : 1 ≤ H)]
    have hlogN_le : Real.log (N : ℝ) ≤ L * (1 + Real.log ((2 * W : ℕ) : ℝ) / L) := by
      have h1 := Real.log_le_log (by exact_mod_cast (by dsimp [N]; nlinarith : 0 < N)) hN2WH
      rw [Real.log_mul (by positivity) hHpos.ne'] at h1
      have h2 : L * (1 + Real.log ((2 * W : ℕ) : ℝ) / L) = L + Real.log ((2 * W : ℕ) : ℝ) := by field_simp [hLpos.ne']
      linarith
    have h1r : (1 + Real.log ((2 * W : ℕ) : ℝ) / L) ^ (1 / 10 : ℝ) ≤ 1 + Real.log ((2 * W : ℕ) : ℝ) / L := by
      have hge1 : (1 : ℝ) ≤ 1 + Real.log ((2 * W : ℕ) : ℝ) / L := by linarith [div_pos hlog2W_pos hLpos]
      have h := Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num : (1 / 10 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at h
    calc (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)
        ≤ (L * (1 + Real.log ((2 * W : ℕ) : ℝ) / L)) ^ (1 / 10 : ℝ) :=
          Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by dsimp [N]; nlinarith : 1 ≤ N))) hlogN_le (by norm_num)
      _ = L ^ (1 / 10 : ℝ) * (1 + Real.log ((2 * W : ℕ) : ℝ) / L) ^ (1 / 10 : ℝ) := Real.mul_rpow hLpos.le (by positivity)
      _ ≤ L ^ (1 / 10 : ℝ) * (1 + Real.log ((2 * W : ℕ) : ℝ) / L) := mul_le_mul_of_nonneg_left h1r (Real.rpow_nonneg hLpos.le _)
      _ = L ^ (1 / 10 : ℝ) + Δ := by
          dsimp only [Δ]; rw [mul_add, mul_one, mul_div_left_comm]; congr 1
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hLpos]; norm_num
  have hexp_lin : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → Real.exp u ≤ 1 + 2 * u := fun u _ hu2 => by
    have h1 := Real.add_one_le_exp (-u); rw [Real.exp_neg] at h1
    have h2 : (1 - u) * Real.exp u ≤ 1 := by
      have h1' : 1 - u ≤ (Real.exp u)⁻¹ := by linarith
      have := mul_le_mul_of_nonneg_right h1' (Real.exp_pos u).le
      rwa [inv_mul_cancel₀ (Real.exp_pos u).ne'] at this
    nlinarith [show 1 ≤ (1 - u) * (1 + 2 * u) by nlinarith]
  have hQ2_le : (Q₂ : ℝ) ≤ ((Q₁ : ℝ) + 1) * (1 + 2 * Δ) := by
    have h1 : (Q₂ : ℝ) ≤ Real.exp (L ^ (1 / 10 : ℝ)) * Real.exp Δ := by
      rw [← Real.exp_add]; exact (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr hlogN_pow)
    exact h1.trans (mul_le_mul (Nat.lt_floor_add_one _).le (hexp_lin Δ hΔ_pos.le (by linarith)) (Real.exp_pos _).le (by positivity))
  set S₁₂ := (Ioc Q₁ Q₂).filter Nat.Prime
  have hS₁₂p : ∀ p ∈ S₁₂, p.Prime := fun _ hp => (mem_filter.mp hp).2
  have hsum_inv : ∑ p ∈ S₁₂, (p : ℝ)⁻¹ ≤ 2 / (Q₁ : ℝ) + 2 * Δ := by
    have hdiff : ((Q₂ - Q₁ : ℕ) : ℝ) / (Q₁ : ℝ) ≤ 2 / (Q₁ : ℝ) + 2 * Δ := by
      rw [Nat.cast_sub hQ₁le₂, div_le_iff₀ hQ₁_pos]
      have : (2 / (Q₁ : ℝ) + 2 * Δ) * (Q₁ : ℝ) = 2 + 2 * Δ * (Q₁ : ℝ) := by field_simp [hQ₁_pos.ne']
      rw [this]; nlinarith
    calc ∑ p ∈ S₁₂, (p : ℝ)⁻¹ ≤ (S₁₂.card : ℝ) / (Q₁ : ℝ) := by
          rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun p hp => inv_anti₀ hQ₁_pos (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1.le)
      _ ≤ ((Q₂ - Q₁ : ℕ) : ℝ) / (Q₁ : ℝ) := div_le_div_of_nonneg_right
          (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Nat.card_Ioc Q₁ Q₂)) hQ₁_pos.le
      _ ≤ _ := hdiff
  set P₁ := primorial Q₁; set P₁₂ := primorialIoc Q₁ Q₂; set P₂ := primorial Q₂
  set M₁ : ℝ := (P₁ : ℝ) / (Nat.totient P₁ : ℝ); set M₁₂ : ℝ := (P₁₂ : ℝ) / (Nat.totient P₁₂ : ℝ)
  have hM₁_nn : 0 ≤ M₁ := by positivity
  have hM₁₂_ge1 : 1 ≤ M₁₂ := prod_primes_div_totient_ge_one hS₁₂p
  have hM₁₂_sub : M₁₂ - 1 ≤ 8 / (Q₁ : ℝ) + 8 * Δ := by
    have h1 : M₁₂ ≤ Real.exp (2 * ∑ p ∈ S₁₂, (p : ℝ)⁻¹) := by
      dsimp only [M₁₂, P₁₂]; unfold primorialIoc
      rw [prod_primes_div_totient_eq hS₁₂p, Finset.mul_sum, Real.exp_sum]
      refine prod_le_prod_nn (fun p hp => inv_nonneg.mpr (by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS₁₂p p hp).two_le
        have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        linarith)) fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS₁₂p p hp).two_le
      have hpinv : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 1 + 2 * (p : ℝ)⁻¹ := by
        rw [inv_le_comm₀ (by rw [sub_pos, inv_lt_one_iff₀]; right; linarith) (by positivity),
          inv_le_iff_one_le_mul₀ (by positivity)]
        have : 0 ≤ (p : ℝ)⁻¹ * (1 - 2 * (p : ℝ)⁻¹) := mul_nonneg (by positivity)
          (sub_nonneg.mpr ((mul_inv_le_iff₀ (by linarith)).mpr (by linarith)))
        linarith
      exact hpinv.trans (by linarith [Real.add_one_le_exp (2 * (p : ℝ)⁻¹)])
    have h2sum : 2 * ∑ p ∈ S₁₂, (p : ℝ)⁻¹ ≤ 4 / (Q₁ : ℝ) + 4 * Δ := by
      have hm := mul_le_mul_of_nonneg_left hsum_inv (by norm_num : (0 : ℝ) ≤ 2)
      exact hm.trans_eq (by ring)
    have hM12_le : M₁₂ ≤ 1 + 2 * (4 / (Q₁ : ℝ) + 4 * Δ) :=
      h1.trans ((Real.exp_le_exp.mpr h2sum).trans
        (hexp_lin (4 / (Q₁ : ℝ) + 4 * Δ) (add_nonneg (div_nonneg (by norm_num) hQ₁_pos.le) (by linarith only [hΔ_pos]))
          (by linarith only [h4Q1, hΔ_small])))
    have h8 : 2 * (4 / (Q₁ : ℝ) + 4 * Δ) = 8 / (Q₁ : ℝ) + 8 * Δ := by ring
    linarith only [hM12_le, h8]
  have hpt : ∀ n : ℕ, |lambdaQ Q₁ n - lambdaQ Q₂ n| ≤
      (M₁₂ - 1) * M₁ + M₁ * ∑ p ∈ S₁₂, if p ∣ n then (1 : ℝ) else 0 :=
    fun n => abs_lambdaQ_sub_le hQ₁le₂ n
  have hM₁_ub : M₁ ≤ Real.exp 8 * L ^ (3 / 10 : ℝ) := by
    have hM : M₁ ≤ Real.exp 8 * (Real.log (Q₁ : ℝ)) ^ 3 := primorial_div_totient_le hQ₁2
    have hlogQ₁ : Real.log (Q₁ : ℝ) ≤ L ^ (1 / 10 : ℝ) := by
      simpa [Real.log_exp] using Real.log_le_log hQ₁_pos (Nat.floor_le (Real.exp_pos _).le : (Q₁ : ℝ) ≤ Real.exp (L ^ (1 / 10 : ℝ)))
    have hpow : (Real.log (Q₁ : ℝ)) ^ 3 ≤ L ^ (3 / 10 : ℝ) := by
      calc _ ≤ (L ^ (1 / 10 : ℝ)) ^ (3 : ℕ) := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q₁))) hlogQ₁ 3
        _ = L ^ (3 / 10 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
    exact hM.trans (mul_le_mul_of_nonneg_left hpow (Real.exp_pos 8).le)
  have havg : (H : ℝ)⁻¹ * ∑ h ∈ Icc 1 H, |lambdaQ Q₁ (W * h + b) - lambdaQ Q₂ (W * h + b)| ≤
      M₁ * (10 / (Q₁ : ℝ) + 10 * Δ + (Q₂ : ℝ) / (H : ℝ)) := by
    have hswap : ∑ h ∈ Icc 1 H, ∑ p ∈ S₁₂, (if p ∣ W * h + b then (1 : ℝ) else 0) ≤
        (H : ℝ) * (∑ p ∈ S₁₂, (p : ℝ)⁻¹) + (Q₂ : ℝ) := by
      rw [Finset.sum_comm]
      have hcard : (S₁₂.card : ℝ) ≤ (Q₂ : ℝ) := by
        have hsub : S₁₂ ⊆ Icc 1 Q₂ := fun p hp => mem_Icc.mpr ⟨(hS₁₂p p hp).pos, (mem_Ioc.mp (mem_filter.mp hp).1).2⟩
        have := Finset.card_le_card hsub; rw [Nat.card_Icc, Nat.add_sub_cancel] at this; exact_mod_cast this
      calc _ ≤ ∑ p ∈ S₁₂, ((H : ℝ) * (p : ℝ)⁻¹ + 1) := Finset.sum_le_sum fun p hp => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hpp := hS₁₂p p hp; have hgt : W < p := lt_of_le_of_lt hQ₁_geW (mem_Ioc.mp (mem_filter.mp hp).1).1
            have hcop : Nat.Coprime W p := (hpp.coprime_iff_not_dvd.mpr fun hd => by
              have := Nat.le_of_dvd (primorial_pos w) hd; omega).symm
            simpa [div_eq_mul_inv] using card_Icc_dvd_linear_le (b := b) (N := H) hpp.pos hcop
        _ = (H : ℝ) * (∑ p ∈ S₁₂, (p : ℝ)⁻¹) + (S₁₂.card : ℝ) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
        _ ≤ _ := by linarith
    have hsum_le := Finset.sum_le_sum fun h (_ : h ∈ Icc 1 H) => hpt (W * h + b)
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.mul_sum] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left (hsum_le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hswap hM₁_nn)))
      (inv_nonneg.mpr hHpos.le)
    have hrew : (H : ℝ)⁻¹ * ((H : ℝ) * ((M₁₂ - 1) * M₁) + M₁ * ((H : ℝ) * ∑ p ∈ S₁₂, (p : ℝ)⁻¹ + (Q₂ : ℝ))) =
        M₁ * ((M₁₂ - 1) + ∑ p ∈ S₁₂, (p : ℝ)⁻¹ + (Q₂ : ℝ) / (H : ℝ)) := by field_simp [hHpos.ne']; ring
    rw [hrew] at hmul
    have hsum10 : (M₁₂ - 1) + ∑ p ∈ S₁₂, (p : ℝ)⁻¹ + (Q₂ : ℝ) / (H : ℝ) ≤
        10 / (Q₁ : ℝ) + 10 * Δ + (Q₂ : ℝ) / (H : ℝ) := by
      have h82 : (8 : ℝ) / (Q₁ : ℝ) + 2 / (Q₁ : ℝ) = 10 / (Q₁ : ℝ) := by ring
      linarith only [hM₁₂_sub, hsum_inv, h82]
    exact hmul.trans (mul_le_mul_of_nonneg_left hsum10 hM₁_nn)
  have hL310 : L ^ (3 / 10 : ℝ) ≤ L := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (3 / 10 : ℝ) ≤ 1 by norm_num)
  have hC1 : 40 * Real.exp 8 / η ≤ C_big := le_max_left _ _
  have ht1 : Real.exp 8 * L ^ (3 / 10 : ℝ) * (10 / (Q₁ : ℝ)) ≤ η / 2 := by
    have hQinv : 10 / (Q₁ : ℝ) ≤ 20 * Real.exp (-(L ^ (1 / 10 : ℝ))) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hQ₁_pos (Real.exp_pos _)]; linarith
    have h1 : 20 * Real.exp 8 * L * Real.exp (-(L ^ (1 / 10 : ℝ))) ≤ η / 2 := by
      have h20 : 20 * Real.exp 8 ≤ C_big * (η / 2) := by
        have := (div_le_iff₀ hη).mp hC1; linarith
      have hbound : C_big * L * Real.exp (-(L ^ (1 / 10 : ℝ))) ≤ 1 :=
        hCbig_L.trans ((min_le_left _ _).trans (by norm_num))
      have h3 : 20 * Real.exp 8 * L * Real.exp (-(L ^ (1 / 10 : ℝ))) ≤
          (η / 2) * (C_big * L * Real.exp (-(L ^ (1 / 10 : ℝ)))) := by
        have hpos : 0 ≤ L * Real.exp (-(L ^ (1 / 10 : ℝ))) := by positivity
        nlinarith
      nlinarith
    calc Real.exp 8 * L ^ (3 / 10 : ℝ) * (10 / (Q₁ : ℝ))
        ≤ Real.exp 8 * L * (20 * Real.exp (-(L ^ (1 / 10 : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hL310 (Real.exp_pos 8).le) hQinv (by positivity) (by positivity)
      _ = 20 * Real.exp 8 * L * Real.exp (-(L ^ (1 / 10 : ℝ))) := by ring
      _ ≤ η / 2 := h1
  have ht2 : Real.exp 8 * L ^ (3 / 10 : ℝ) * (10 * Δ) ≤ η / 4 := by
    have hL35 : L ^ (1 / 2 : ℝ) ≤ L ^ (3 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hprod : L ^ (3 / 10 : ℝ) * Δ = Real.log ((2 * W : ℕ) : ℝ) / L ^ (3 / 5 : ℝ) := by
      dsimp only [Δ]
      have h1 : L ^ (3 / 10 : ℝ) * L ^ (-(9 / 10 : ℝ)) = L ^ (-(3 / 5 : ℝ)) := by
        rw [← Real.rpow_add hLpos]; norm_num
      rw [show L ^ (3 / 10 : ℝ) * (Real.log ((2 * W : ℕ) : ℝ) * L ^ (-(9 / 10 : ℝ))) =
          Real.log ((2 * W : ℕ) : ℝ) * (L ^ (3 / 10 : ℝ) * L ^ (-(9 / 10 : ℝ))) by ring,
        h1, Real.rpow_neg hLpos.le, ← div_eq_mul_inv]
    have hge : 40 * Real.exp 8 * Real.log ((2 * W : ℕ) : ℝ) / η ≤ L ^ (3 / 5 : ℝ) :=
      ((le_max_right _ _).trans hL_half).trans hL35
    rw [show Real.exp 8 * L ^ (3 / 10 : ℝ) * (10 * Δ) = 10 * Real.exp 8 * (L ^ (3 / 10 : ℝ) * Δ) by ring,
      hprod, ← mul_div_assoc, div_le_iff₀ (Real.rpow_pos_of_pos hLpos _)]
    have hmul := (div_le_iff₀ hη).mp hge; linarith
  have ht3 : Real.exp 8 * L ^ (3 / 10 : ℝ) * ((Q₂ : ℝ) / (H : ℝ)) ≤ η / 4 := by
    have hQ2_sq : (Q₂ : ℝ) ≤ Real.sqrt (H : ℝ) := by
      have hsq : Real.sqrt (H : ℝ) = Real.exp (L / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hHpos]; congr 1; ring
      rw [hsq]
      have hL10 : L ^ (1 / 10 : ℝ) ≤ L / 4 := by
        have h1 : L ^ (1 / 10 : ℝ) ≤ Real.sqrt L := by
          rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h2 : 4 * Real.sqrt L ≤ L := by
          have : (4 : ℝ) ≤ Real.sqrt L := (Real.le_sqrt (by norm_num) hLpos.le).mpr (by linarith)
          nlinarith [Real.mul_self_sqrt hLpos.le]
        linarith
      exact ((Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr hlogN_pow)).trans
        (Real.exp_le_exp.mpr (by linarith))
    have hsq_pos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hHpos
    have hsq_lb : (40 * Real.exp 8 / η) * L ≤ Real.sqrt (H : ℝ) :=
      (mul_le_mul_of_nonneg_right hC1 hLpos.le).trans hHe_pair.2
    calc Real.exp 8 * L ^ (3 / 10 : ℝ) * ((Q₂ : ℝ) / (H : ℝ))
        ≤ Real.exp 8 * L * (Real.sqrt (H : ℝ) / (H : ℝ)) := by gcongr
      _ = Real.exp 8 * L / Real.sqrt (H : ℝ) := by
          have h2 := Real.mul_self_sqrt hHpos.le; field_simp [hHpos.ne', hsq_pos.ne']; linarith
      _ ≤ Real.exp 8 * L / ((40 * Real.exp 8 / η) * L) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_lb
      _ = η / 40 := by field_simp [hLpos.ne', (Real.exp_pos 8).ne', hη.ne']
      _ ≤ η / 4 := by linarith
  calc _ ≤ (Real.exp 8 * L ^ (3 / 10 : ℝ)) * (10 / (Q₁ : ℝ) + 10 * Δ + (Q₂ : ℝ) / (H : ℝ)) :=
        havg.trans (mul_le_mul_of_nonneg_right hM₁_ub (by positivity))
    _ = Real.exp 8 * L ^ (3 / 10 : ℝ) * (10 / (Q₁ : ℝ)) +
        Real.exp 8 * L ^ (3 / 10 : ℝ) * (10 * Δ) +
        Real.exp 8 * L ^ (3 / 10 : ℝ) * ((Q₂ : ℝ) / (H : ℝ)) := by ring
    _ ≤ η / 2 + η / 4 + η / 4 := by linarith
    _ = η := by ring

end

end MrtTt2018
