import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Base

namespace Mr2016
noncomputable section
open Real Finset

private theorem blk1_abs_muR_le_one (n : ℕ) : |muR n| ≤ 1 := by
  unfold muR
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

private theorem blk1_abs_lamR_le_one (n : ℕ) : |lamR n| ≤ 1 := by
  unfold lamR
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ArithmeticFunction.liouville_apply hn]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]

private theorem blk1_lamR_mul (m n : ℕ) : lamR (m * n) = lamR m * lamR n := by
  unfold lamR
  rw [ArithmeticFunction.liouville_apply_mul]
  push_cast
  rfl

private theorem blk1_rpow_k200 {X : ℝ} (hX : 0 ≤ X) (k : ℕ) (r : ℝ) (hr : r = (k : ℝ) / 200) :
    X ^ r = (X ^ (1 / 200 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX, hr]
  ring_nf

private theorem blk1_sqrt_exp_le_rpow {C₀ x : ℝ} (hC₀ : 0 < C₀)
    (hx1 : Real.exp (Real.exp 1) ≤ x) (hx2 : Real.exp ((200 * C₀) ^ 2) ≤ x) :
    Real.sqrt x * Real.exp (C₀ * Real.sqrt (Real.log x) / Real.log (Real.log x)) ≤
      x ^ (101 / 200 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx1
  have hlogx_ge_e : Real.exp 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx1
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hlogx_ge_e
  have hloglogx_ge1 : 1 ≤ Real.log (Real.log x) :=
    (Real.le_log_iff_exp_le hlogx_pos).mpr hlogx_ge_e
  have hlogx_ge_sq : (200 * C₀) ^ 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx2
  have hsqrt_ge : 200 * C₀ ≤ Real.sqrt (Real.log x) := Real.le_sqrt_of_sq_le hlogx_ge_sq
  have hsq : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x :=
    Real.mul_self_sqrt hlogx_pos.le
  have hnum : C₀ * Real.sqrt (Real.log x) ≤ (1 / 200 : ℝ) * Real.log x := by
    have hnn : 0 ≤ Real.sqrt (Real.log x) := Real.sqrt_nonneg _
    nlinarith
  have hdiv : C₀ * Real.sqrt (Real.log x) / Real.log (Real.log x) ≤ (1 / 200 : ℝ) * Real.log x := by
    calc C₀ * Real.sqrt (Real.log x) / Real.log (Real.log x)
        ≤ C₀ * Real.sqrt (Real.log x) / 1 :=
          div_le_div_of_nonneg_left (mul_nonneg hC₀.le (Real.sqrt_nonneg _))
            (by norm_num) hloglogx_ge1
      _ = C₀ * Real.sqrt (Real.log x) := div_one _
      _ ≤ (1 / 200 : ℝ) * Real.log x := hnum
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos, Real.rpow_def_of_pos hx_pos, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

private theorem blk1_abs_sum_filter_le (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1)
    (y : ℝ) (hy : 0 ≤ y) (hs : s ⊆ Finset.Icc 1 ⌊y⌋₊) :
    |∑ n ∈ s, f n| ≤ y := by
  calc |∑ n ∈ s, f n|
      ≤ ∑ n ∈ s, |f n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ s, (1 : ℝ) := Finset.sum_le_sum fun n _ => hf n
    _ = (s.card : ℝ) := by simp
    _ ≤ ((Finset.Icc 1 ⌊y⌋₊).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hs)
    _ = (⌊y⌋₊ : ℝ) := by simp [Nat.card_Icc]
    _ ≤ y := Nat.floor_le hy

private theorem blk1_sum_lamR_reduce (y : ℝ) (hy : 0 ≤ y) (q b : ℕ) (hq : 1 ≤ q) :
    |∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q = b % q), lamR n| ≤
      |∑ m ∈ (Finset.Icc 1 ⌊y / (Nat.gcd (b % q) q : ℝ)⌋₊).filter
        (fun m => m % (q / Nat.gcd (b % q) q) = ((b % q) / Nat.gcd (b % q) q) % (q / Nat.gcd (b % q) q)),
        lamR m| := by
  let d₀ : ℕ := Nat.gcd (b % q) q
  let q₀ : ℕ := q / d₀
  let a₀ : ℕ := (b % q) / d₀
  have hd₀_pos : 0 < d₀ := Nat.gcd_pos_of_pos_right (b % q) (by omega)
  have hd₀_pos_R : (0 : ℝ) < (d₀ : ℝ) := Nat.cast_pos.mpr hd₀_pos
  have hd₀_dvd_q : d₀ ∣ q := Nat.gcd_dvd_right (b % q) q
  have hd₀_dvd_r : d₀ ∣ b % q := Nat.gcd_dvd_left (b % q) q
  have hd₀q₀ : d₀ * q₀ = q := Nat.mul_div_cancel' hd₀_dvd_q
  have hd₀a₀ : d₀ * a₀ = b % q := Nat.mul_div_cancel' hd₀_dvd_r
  have hbij :
      ∑ m ∈ (Finset.Icc 1 ⌊y / (d₀ : ℝ)⌋₊).filter (fun m => m % q₀ = a₀ % q₀), lamR (d₀ * m) =
        ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q = b % q), lamR n := by
    refine Finset.sum_bij (fun m _ => d₀ * m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      rcases hm with ⟨⟨hm1, hm2⟩, hm_mod⟩
      refine ⟨⟨by nlinarith, ?_⟩, ?_⟩
      · apply Nat.le_floor
        have hm2' : (m : ℝ) ≤ y / (d₀ : ℝ) :=
          (Nat.le_floor_iff (div_nonneg hy hd₀_pos_R.le)).mp hm2
        have hmul : (d₀ : ℝ) * (m : ℝ) ≤ (d₀ : ℝ) * (y / (d₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hm2' hd₀_pos_R.le
        rw [mul_div_cancel₀ _ hd₀_pos_R.ne'] at hmul
        exact_mod_cast hmul
      · rw [← hd₀q₀, Nat.mul_mod_mul_left, hm_mod, ← Nat.mul_mod_mul_left, hd₀a₀, hd₀q₀,
          Nat.mod_mod]
    · intro m₁ _ m₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hd₀_pos heq
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨hn1, hn2⟩, hn_mod⟩
      have hd₀_dvd_n : d₀ ∣ n := by
        have hdiv : q * (n / q) + n % q = n := Nat.div_add_mod n q
        rw [← hdiv, hn_mod]
        exact dvd_add (dvd_mul_of_dvd_left hd₀_dvd_q _) hd₀_dvd_r
      refine ⟨n / d₀, ?_, Nat.mul_div_cancel' hd₀_dvd_n⟩
      have hdm : d₀ * (n / d₀) = n := Nat.mul_div_cancel' hd₀_dvd_n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases Nat.eq_zero_or_pos (n / d₀) with hm0 | hm0
        · rw [hm0, mul_zero] at hdm
          omega
        · exact hm0
      · apply Nat.le_floor
        have hn2' : (n : ℝ) ≤ y := (Nat.le_floor_iff hy).mp hn2
        rw [le_div_iff₀ hd₀_pos_R]
        have hcast : ((n / d₀ : ℕ) : ℝ) * (d₀ : ℝ) = (n : ℝ) := by
          rw [mul_comm]
          exact_mod_cast hdm
        linarith
      · apply Nat.eq_of_mul_eq_mul_left hd₀_pos
        rw [← Nat.mul_mod_mul_left, ← Nat.mul_mod_mul_left, hdm, hd₀q₀, hd₀a₀, hn_mod,
          Nat.mod_mod]
    · intro m _
      rfl
  have hsum_eq :
      ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q = b % q), lamR n =
        lamR d₀ *
          ∑ m ∈ (Finset.Icc 1 ⌊y / (d₀ : ℝ)⌋₊).filter (fun m => m % q₀ = a₀ % q₀), lamR m := by
    rw [← hbij]
    calc ∑ m ∈ (Finset.Icc 1 ⌊y / (d₀ : ℝ)⌋₊).filter (fun m => m % q₀ = a₀ % q₀), lamR (d₀ * m)
        = ∑ m ∈ (Finset.Icc 1 ⌊y / (d₀ : ℝ)⌋₊).filter (fun m => m % q₀ = a₀ % q₀),
            lamR d₀ * lamR m := by
          refine Finset.sum_congr rfl fun m _ => blk1_lamR_mul d₀ m
      _ = lamR d₀ *
            ∑ m ∈ (Finset.Icc 1 ⌊y / (d₀ : ℝ)⌋₊).filter (fun m => m % q₀ = a₀ % q₀), lamR m := by
          rw [← Finset.mul_sum]
  rw [hsum_eq, abs_mul]
  calc |lamR d₀| *
          |∑ m ∈ (Finset.Icc 1 ⌊y / (d₀ : ℝ)⌋₊).filter (fun m => m % q₀ = a₀ % q₀), lamR m|
      ≤ 1 *
          |∑ m ∈ (Finset.Icc 1 ⌊y / (d₀ : ℝ)⌋₊).filter (fun m => m % q₀ = a₀ % q₀), lamR m| :=
        mul_le_mul_of_nonneg_right (blk1_abs_lamR_le_one d₀) (abs_nonneg _)
    _ = |∑ m ∈ (Finset.Icc 1 ⌊y / (d₀ : ℝ)⌋₊).filter (fun m => m % q₀ = a₀ % q₀), lamR m| :=
        one_mul _

/-- GRH Mertens bounds, from `ApAllModuliGrhClosure` (`q = 1`; every residue class mod `q` is
reduced to a coprime class mod `q / gcd(b, q)` by complete multiplicativity of lambda). -/
theorem grh_mertens (hGRH : GRH) :
    ∃ C : ℝ, 0 < C ∧
      (∀ y : ℝ, 0 ≤ y → |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, muR n| ≤ C * y ^ (101 / 200 : ℝ)) ∧
      (∀ (y : ℝ) (q b : ℕ), 0 ≤ y → 1 ≤ q →
        |∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q = b % q), lamR n| ≤
          C * (y ^ (101 / 200 : ℝ) + (q : ℝ) ^ 3)) := by
  obtain ⟨C₀, K, x₀, hC₀, hK, hx₀, hAP⟩ := Conjectures.NegMoments.ApAllModuliGrhClosure hGRH
  let x₁ : ℝ := max x₀ (max (Real.exp (Real.exp 1)) (Real.exp ((200 * C₀) ^ 2)))
  have hx₁_ge_x₀ : x₀ ≤ x₁ := le_max_left _ _
  have hx₁_ge_ee : Real.exp (Real.exp 1) ≤ x₁ :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hx₁_ge_sq : Real.exp ((200 * C₀) ^ 2) ≤ x₁ :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hx₁_ge_one : 1 ≤ x₁ := by
    have h1 : (1 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    exact h1.trans (hx₀.trans hx₁_ge_x₀)
  let C : ℝ := max K x₁
  have hC_pos : 0 < C := lt_of_lt_of_le hK (le_max_left _ _)
  have hK_le_C : K ≤ C := le_max_left _ _
  have hx₁_le_C : x₁ ≤ C := le_max_right _ _
  have hAP_rpow : ∀ (x : ℝ) (q a : ℕ), x₁ ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.sqrt x → Nat.Coprime a q →
      |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), muR n| ≤
        K * x ^ (101 / 200 : ℝ) ∧
      |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), lamR n| ≤
        K * x ^ (101 / 200 : ℝ) := by
    intro x q a hx hq hqle hcop
    have hres := hAP x (hx₁_ge_x₀.trans hx) q a hq hqle hcop
    have hmin_le :
        min (1 + x / (q : ℝ))
          (min (Real.sqrt x * Real.exp (C₀ * Real.sqrt (Real.log x) / Real.log (Real.log x)))
            (Real.sqrt x * Real.log x ^ (5 / 4 : ℝ) *
              Real.exp (C₀ * Real.log x / Real.log (2 * (q : ℝ))))) ≤
        x ^ (101 / 200 : ℝ) := by
      exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
        (blk1_sqrt_exp_le_rpow hC₀ (hx₁_ge_ee.trans hx) (hx₁_ge_sq.trans hx)))
    have hKmin : K *
        min (1 + x / (q : ℝ))
          (min (Real.sqrt x * Real.exp (C₀ * Real.sqrt (Real.log x) / Real.log (Real.log x)))
            (Real.sqrt x * Real.log x ^ (5 / 4 : ℝ) *
              Real.exp (C₀ * Real.log x / Real.log (2 * (q : ℝ))))) ≤
        K * x ^ (101 / 200 : ℝ) :=
      mul_le_mul_of_nonneg_left hmin_le hK.le
    exact ⟨hres.1.trans hKmin, hres.2.trans hKmin⟩
  refine ⟨C, hC_pos, ?_, ?_⟩
  · intro y hy
    by_cases hy1 : y < 1
    · have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy1
      rw [hfl]
      have hemp : Finset.Icc (1 : ℕ) 0 = ∅ := by
        ext n
        simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sum_empty, abs_zero]
      exact mul_nonneg hC_pos.le (Real.rpow_nonneg hy _)
    · push Not at hy1
      by_cases hyx : y < x₁
      · have htriv : |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, muR n| ≤ y :=
          blk1_abs_sum_filter_le _ muR blk1_abs_muR_le_one y hy (Finset.Subset.refl _)
        have hy_rpow : 1 ≤ y ^ (101 / 200 : ℝ) := Real.one_le_rpow hy1 (by norm_num)
        calc |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, muR n|
            ≤ y := htriv
          _ ≤ x₁ := hyx.le
          _ ≤ C := hx₁_le_C
          _ = C * 1 := (mul_one C).symm
          _ ≤ C * y ^ (101 / 200 : ℝ) := mul_le_mul_of_nonneg_left hy_rpow hC_pos.le
      · push Not at hyx
        have hsqrt1 : ((1 : ℕ) : ℝ) ≤ Real.sqrt y := by
          rw [Nat.cast_one]
          exact Real.le_sqrt_of_sq_le (by linarith)
        have hbd := (hAP_rpow y 1 0 hyx (le_refl 1) hsqrt1 (Nat.coprime_one_right 0)).1
        have hfilt : (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % 1 = 0 % 1) = Finset.Icc 1 ⌊y⌋₊ := by
          ext n
          simp [Nat.mod_one]
        rw [hfilt] at hbd
        exact hbd.trans (mul_le_mul_of_nonneg_right hK_le_C (Real.rpow_nonneg hy _))
  · intro y q b hy hq
    by_cases hbig : x₁ * (q : ℝ) ^ 3 ≤ y
    · let d₀ : ℕ := Nat.gcd (b % q) q
      let q₀ : ℕ := q / d₀
      let a₀ : ℕ := (b % q) / d₀
      have hd₀_pos : 0 < d₀ := Nat.gcd_pos_of_pos_right (b % q) (by omega)
      have hd₀_le_q : d₀ ≤ q := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right (b % q) q)
      have hd₀_pos_R : (0 : ℝ) < (d₀ : ℝ) := Nat.cast_pos.mpr hd₀_pos
      have hd₀_ge1_R : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀_pos
      have hq_ge1_R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hq₀_ge1 : 1 ≤ q₀ := by
        have hmul : d₀ * q₀ = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right (b % q) q)
        rcases Nat.eq_zero_or_pos q₀ with h0 | h0
        · rw [h0, mul_zero] at hmul
          omega
        · exact h0
      have hq₀_le_q : q₀ ≤ q := Nat.div_le_self q d₀
      have hcop : Nat.Coprime a₀ q₀ := Nat.coprime_div_gcd_div_gcd hd₀_pos
      have hx_ge : x₁ * (q : ℝ) ^ 2 ≤ y / (d₀ : ℝ) := by
        rw [le_div_iff₀ hd₀_pos_R]
        have hd₀_le_q_R : (d₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hd₀_le_q
        calc x₁ * (q : ℝ) ^ 2 * (d₀ : ℝ)
            ≤ x₁ * (q : ℝ) ^ 2 * (q : ℝ) :=
              mul_le_mul_of_nonneg_left hd₀_le_q_R (by positivity)
          _ = x₁ * (q : ℝ) ^ 3 := by ring
          _ ≤ y := hbig
      have hx_ge_x₁ : x₁ ≤ y / (d₀ : ℝ) := by
        have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
        have h1 : x₁ * 1 ≤ x₁ * (q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hq2 (by linarith)
        linarith
      have hq₀_le_sqrt : (q₀ : ℝ) ≤ Real.sqrt (y / (d₀ : ℝ)) := by
        apply Real.le_sqrt_of_sq_le
        have hq₀_le_q_R : (q₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq₀_le_q
        have hsq : (q₀ : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith
        have h1 : (q : ℝ) ^ 2 ≤ x₁ * (q : ℝ) ^ 2 := by nlinarith
        linarith
      have hred := blk1_sum_lamR_reduce y hy q b hq
      have hbd := (hAP_rpow (y / (d₀ : ℝ)) q₀ a₀ hx_ge_x₁ hq₀_ge1 hq₀_le_sqrt hcop).2
      have hdiv_le : y / (d₀ : ℝ) ≤ y := div_le_self hy hd₀_ge1_R
      have hrpow_le : (y / (d₀ : ℝ)) ^ (101 / 200 : ℝ) ≤ y ^ (101 / 200 : ℝ) :=
        Real.rpow_le_rpow (div_nonneg hy hd₀_pos_R.le) hdiv_le (by norm_num)
      have hq3_nn : (0 : ℝ) ≤ (q : ℝ) ^ 3 := by positivity
      calc |∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q = b % q), lamR n|
          ≤ |∑ m ∈ (Finset.Icc 1 ⌊y / (d₀ : ℝ)⌋₊).filter (fun m => m % q₀ = a₀ % q₀), lamR m| :=
            hred
        _ ≤ K * (y / (d₀ : ℝ)) ^ (101 / 200 : ℝ) := hbd
        _ ≤ K * y ^ (101 / 200 : ℝ) := mul_le_mul_of_nonneg_left hrpow_le hK.le
        _ ≤ C * y ^ (101 / 200 : ℝ) :=
            mul_le_mul_of_nonneg_right hK_le_C (Real.rpow_nonneg hy _)
        _ ≤ C * (y ^ (101 / 200 : ℝ) + (q : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hq3_nn) hC_pos.le
    · push Not at hbig
      have htriv :
          |∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q = b % q), lamR n| ≤ y :=
        blk1_abs_sum_filter_le _ lamR blk1_abs_lamR_le_one y hy (Finset.filter_subset _ _)
      have hy_rpow_nn : (0 : ℝ) ≤ y ^ (101 / 200 : ℝ) := Real.rpow_nonneg hy _
      calc |∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q = b % q), lamR n|
          ≤ y := htriv
        _ ≤ x₁ * (q : ℝ) ^ 3 := hbig.le
        _ ≤ C * (q : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hx₁_le_C (by positivity)
        _ ≤ C * (y ^ (101 / 200 : ℝ) + (q : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hy_rpow_nn) hC_pos.le

/-- Part 1 for `h ≥ X^(51/100)`: the short sums of mu are pointwise `O(X^(101/200))`. -/
theorem part1_regimeA (hGRH : GRH) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X h : ℝ, X₀ ≤ X → X ^ (51 / 100 : ℝ) ≤ h → h ≤ X →
      p1Sum muR X h ≤ ε := by
  obtain ⟨C, hC_pos, hmu, _⟩ := grh_mertens hGRH
  intro ε hε
  let M : ℝ := 36 * C ^ 2 / ε
  have hM_pos : 0 < M := by positivity
  refine ⟨max 1 (M ^ 100), le_max_left _ _, ?_⟩
  intro X h hX hh_lo hh_hi
  have hX1 : 1 ≤ X := (le_max_left 1 (M ^ 100)).trans hX
  have hXM : M ^ 100 ≤ X := (le_max_right 1 (M ^ 100)).trans hX
  have hX0 : 0 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = X ^ (1 / 200 : ℝ) := ⟨_, rfl⟩
  have hv_ge1 : 1 ≤ v := by
    rw [hv]
    exact Real.one_le_rpow hX1 (by norm_num)
  have hv_pos : 0 < v := by linarith
  have hv200 : v ^ 200 = X := by
    rw [hv, ← blk1_rpow_k200 hX0 200 1 (by norm_num), Real.rpow_one]
  have hv102 : v ^ 102 = X ^ (51 / 100 : ℝ) := by
    rw [hv, ← blk1_rpow_k200 hX0 102 (51 / 100) (by norm_num)]
  have hv101 : v ^ 101 = X ^ (101 / 200 : ℝ) := by
    rw [hv, ← blk1_rpow_k200 hX0 101 (101 / 200) (by norm_num)]
  have hh_pos : 0 < h := lt_of_lt_of_le (by rw [← hv102]; positivity) hh_lo
  have h3_rpow : (3 : ℝ) ^ (101 / 200 : ℝ) ≤ 3 := by
    calc (3 : ℝ) ^ (101 / 200 : ℝ)
        ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 3 := Real.rpow_one 3
  have h3X_rpow : (3 * X) ^ (101 / 200 : ℝ) ≤ 3 * v ^ 101 := by
    rw [Real.mul_rpow (by norm_num) hX0, ← hv101]
    exact mul_le_mul_of_nonneg_right h3_rpow (by positivity)
  have hpt : ∀ x ∈ Finset.Icc ⌊X⌋₊ (2 * ⌊X⌋₊ - 1),
      ((1 / h) * |∑ n ∈ Finset.Icc (x + 1) (x + ⌊h⌋₊), muR n|) ^ 2 ≤ 36 * C ^ 2 / v ^ 2 := by
    intro x hx
    simp only [Finset.mem_Icc] at hx
    have hsplit : Finset.Icc 1 (x + ⌊h⌋₊) = Finset.Icc 1 x ∪ Finset.Icc (x + 1) (x + ⌊h⌋₊) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 x) (Finset.Icc (x + 1) (x + ⌊h⌋₊)) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_Icc] at hn1 hn2
      omega
    have hsum_diff :
        ∑ n ∈ Finset.Icc (x + 1) (x + ⌊h⌋₊), muR n =
          (∑ n ∈ Finset.Icc 1 (x + ⌊h⌋₊), muR n) - ∑ n ∈ Finset.Icc 1 x, muR n := by
      have hadd := Finset.sum_union hdisj (f := muR)
      rw [← hsplit] at hadd
      linarith
    have hx_le_2X : (x : ℝ) ≤ 2 * X := by
      have h1 : x ≤ 2 * ⌊X⌋₊ := by omega
      have h2 : (x : ℝ) ≤ 2 * (⌊X⌋₊ : ℝ) := by exact_mod_cast h1
      linarith [Nat.floor_le hX0]
    have hxh_le_3X : ((x + ⌊h⌋₊ : ℕ) : ℝ) ≤ 3 * X := by
      rw [Nat.cast_add]
      linarith [Nat.floor_le hh_pos.le]
    have hbd1 : |∑ n ∈ Finset.Icc 1 (x + ⌊h⌋₊), muR n| ≤ 3 * C * v ^ 101 := by
      have h1 := hmu ((x + ⌊h⌋₊ : ℕ) : ℝ) (Nat.cast_nonneg _)
      rw [Nat.floor_natCast] at h1
      have h2 : ((x + ⌊h⌋₊ : ℕ) : ℝ) ^ (101 / 200 : ℝ) ≤ (3 * X) ^ (101 / 200 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hxh_le_3X (by norm_num)
      calc |∑ n ∈ Finset.Icc 1 (x + ⌊h⌋₊), muR n|
          ≤ C * ((x + ⌊h⌋₊ : ℕ) : ℝ) ^ (101 / 200 : ℝ) := h1
        _ ≤ C * (3 * X) ^ (101 / 200 : ℝ) := mul_le_mul_of_nonneg_left h2 hC_pos.le
        _ ≤ C * (3 * v ^ 101) := mul_le_mul_of_nonneg_left h3X_rpow hC_pos.le
        _ = 3 * C * v ^ 101 := by ring
    have hbd2 : |∑ n ∈ Finset.Icc 1 x, muR n| ≤ 3 * C * v ^ 101 := by
      have h1 := hmu (x : ℝ) (Nat.cast_nonneg _)
      rw [Nat.floor_natCast] at h1
      have h2 : (x : ℝ) ^ (101 / 200 : ℝ) ≤ (3 * X) ^ (101 / 200 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (by norm_num)
      calc |∑ n ∈ Finset.Icc 1 x, muR n|
          ≤ C * (x : ℝ) ^ (101 / 200 : ℝ) := h1
        _ ≤ C * (3 * X) ^ (101 / 200 : ℝ) := mul_le_mul_of_nonneg_left h2 hC_pos.le
        _ ≤ C * (3 * v ^ 101) := mul_le_mul_of_nonneg_left h3X_rpow hC_pos.le
        _ = 3 * C * v ^ 101 := by ring
    have habs_diff : |∑ n ∈ Finset.Icc (x + 1) (x + ⌊h⌋₊), muR n| ≤ 6 * C * v ^ 101 := by
      rw [hsum_diff]
      calc |(∑ n ∈ Finset.Icc 1 (x + ⌊h⌋₊), muR n) - ∑ n ∈ Finset.Icc 1 x, muR n|
          ≤ |∑ n ∈ Finset.Icc 1 (x + ⌊h⌋₊), muR n| + |∑ n ∈ Finset.Icc 1 x, muR n| :=
            abs_sub _ _
        _ ≤ 3 * C * v ^ 101 + 3 * C * v ^ 101 := add_le_add hbd1 hbd2
        _ = 6 * C * v ^ 101 := by ring
    have hdiv_le : (1 / h) * |∑ n ∈ Finset.Icc (x + 1) (x + ⌊h⌋₊), muR n| ≤ 6 * C / v := by
      have hv102_le_h : v ^ 102 ≤ h := by rw [hv102]; exact hh_lo
      have hinv : 1 / h ≤ 1 / v ^ 102 := one_div_le_one_div_of_le (by positivity) hv102_le_h
      calc (1 / h) * |∑ n ∈ Finset.Icc (x + 1) (x + ⌊h⌋₊), muR n|
          ≤ (1 / v ^ 102) * (6 * C * v ^ 101) :=
            mul_le_mul hinv habs_diff (abs_nonneg _) (by positivity)
        _ = 6 * C / v := by field_simp [hv_pos.ne']
    have hsq_le : ((1 / h) * |∑ n ∈ Finset.Icc (x + 1) (x + ⌊h⌋₊), muR n|) ^ 2 ≤
        (6 * C / v) ^ 2 := by
      have hnn : 0 ≤ (1 / h) * |∑ n ∈ Finset.Icc (x + 1) (x + ⌊h⌋₊), muR n| := by positivity
      exact pow_le_pow_left₀ hnn hdiv_le 2
    calc ((1 / h) * |∑ n ∈ Finset.Icc (x + 1) (x + ⌊h⌋₊), muR n|) ^ 2
        ≤ (6 * C / v) ^ 2 := hsq_le
      _ = 36 * C ^ 2 / v ^ 2 := by ring
  have hcard : (Finset.Icc ⌊X⌋₊ (2 * ⌊X⌋₊ - 1)).card = ⌊X⌋₊ := by
    have hfl1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX1)
    rw [Nat.card_Icc]
    omega
  have hv2_ge_M : M ≤ v ^ 2 := by
    apply le_of_pow_le_pow_left₀ (by norm_num : 100 ≠ 0) (by positivity)
    have hp : (v ^ 2) ^ 100 = v ^ 200 := by ring
    rw [hp, hv200]
    exact hXM
  have hfinal : 36 * C ^ 2 / v ^ 2 ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have hMeq : M * ε = 36 * C ^ 2 := div_mul_cancel₀ _ hε.ne'
    nlinarith only [hv2_ge_M, hMeq, hε]
  unfold p1Sum
  calc (1 / X) * ∑ x ∈ Finset.Icc ⌊X⌋₊ (2 * ⌊X⌋₊ - 1),
          ((1 / h) * |∑ n ∈ Finset.Icc (x + 1) (x + ⌊h⌋₊), muR n|) ^ 2
      ≤ (1 / X) * ∑ _x ∈ Finset.Icc ⌊X⌋₊ (2 * ⌊X⌋₊ - 1), (36 * C ^ 2 / v ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ = (1 / X) * ((⌊X⌋₊ : ℝ) * (36 * C ^ 2 / v ^ 2)) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ ≤ (1 / X) * (X * (36 * C ^ 2 / v ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Nat.floor_le hX0) (by positivity)) (by positivity)
    _ = 36 * C ^ 2 / v ^ 2 := by field_simp [hX_pos.ne']
    _ ≤ ε := hfinal

end
end Mr2016
