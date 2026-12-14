import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionBonfFI

/-!
# Type II Dispersion: Pre-Cauchy-Schwarz L¹ Tails and Clean Reduction (FI 1998)
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 6: Pre-Cauchy-Schwarz `L¹` Tails and Clean Dispersion Reduction -/

/-- Cardinality of `{z ∈ gBoxAll D₀ D₁ : z.norm = d}` is at most `4 * τ(d)` for every odd `d ≥ 1`. -/
private lemma card_gBoxAll_norm_eq_le {D₀ D₁ d : ℕ} (hd : 1 ≤ d) (hodd : Odd d) :
    ((gBoxAll D₀ D₁).filter (fun z => z.norm.toNat = d)).card ≤ 4 * d.divisors.card := by
  -- Every `z ∈ gBoxAll` with `z.norm = d` has a unique primary associate `u⁻¹ * z` with `u ∈ {1, -1, i, -i}`,
  -- and there are `fiModelWeight d ≤ d.divisors.card` primary primitive Gaussian integers of norm `d`.
  set S := (gBoxAll D₀ D₁).filter (fun z => z.norm.toNat = d)
  set U : Finset GaussianInt := {1, -1, ⟨0, 1⟩, ⟨0, -1⟩}
  have hsub : S ⊆ (U ×ˢ primPrimary d).image (fun p => p.1 * p.2) := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzBox, hzN⟩
    rcases mem_gBoxAll_iff.mp hzBox with ⟨hz_prim, hz_odd, _, _⟩
    have hz_norm : z.norm = (d : ℤ) := by
      have hnn := gnorm_nonneg z
      omega
    obtain ⟨w, ⟨hw_assoc, hw_prim⟩, _⟩ := exists_unique_primary_associate hz_odd
    rcases hw_assoc.symm with ⟨u, hu⟩
    have hw_prim_g : IsPrimitive w := by
      unfold IsPrimitive
      by_contra hne1
      have hg0 : Int.gcd w.re w.im ≠ 0 := by
        intro h0
        have hr0 : w.re = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left h0)
        have hi0 : w.im = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right h0)
        have hw0 : w = 0 := by ext <;> assumption
        rw [hw0, zero_mul] at hu; rw [← hu] at hz_odd; simp at hz_odd
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
      have hre : (q : ℤ) ∣ w.re := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hqdvd (Nat.gcd_dvd_left _ _)))
      have him : (q : ℤ) ∣ w.im := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hqdvd (Nat.gcd_dvd_right _ _)))
      have hqz_re : (q : ℤ) ∣ z.re := by
        rw [← hu, gmul_re]; exact dvd_sub (dvd_mul_of_dvd_left hre _) (dvd_mul_of_dvd_left him _)
      have hqz_im : (q : ℤ) ∣ z.im := by
        rw [← hu, gmul_im]; exact dvd_add (dvd_mul_of_dvd_left hre _) (dvd_mul_of_dvd_left him _)
      have hqg : q ∣ Int.gcd z.re z.im :=
        Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hqz_re))
          (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hqz_im))
      rw [hz_prim] at hqg; exact hq.not_dvd_one hqg
    have hw_norm : w.norm = (d : ℤ) := by
      have hun : (u : GaussianInt).norm = 1 := by
        rcases gaussian_unit_cases u with h | h | h | h <;> rw [h] <;> norm_num [Zsqrtd.norm]
      have hn := congrArg Zsqrtd.norm hu
      rw [Zsqrtd.norm_mul, hun, mul_one] at hn
      exact hn.trans hz_norm
    have hu_mem : (u : GaussianInt) ∈ U := by
      rcases gaussian_unit_cases u with h | h | h | h <;> simp [U, h]
    rw [Finset.mem_image]
    refine ⟨((u : GaussianInt), w), Finset.mem_product.mpr ⟨hu_mem,
      mem_primPrimary_iff.mpr ⟨hw_prim, hw_prim_g, hw_norm⟩⟩, ?_⟩
    rw [mul_comm]; exact hu
  calc S.card ≤ ((U ×ˢ primPrimary d).image (fun p => p.1 * p.2)).card := Finset.card_le_card hsub
    _ ≤ (U ×ˢ primPrimary d).card := Finset.card_image_le
    _ = U.card * (primPrimary d).card := Finset.card_product _ _
    _ ≤ 4 * d.divisors.card := by
        have hU4 : U.card ≤ 4 := by decide
        have hP : (primPrimary d).card ≤ d.divisors.card := by
          rw [card_primPrimary_eq_fiModelWeight d hd hodd]
          exact fiModelWeight_le_divisors_card d
        exact Nat.mul_le_mul hU4 hP

/-- Counting bound for `w ∈ gBoxPrimary M₀ M₁` with `IsFIPairK k δ_ang w z` for a fixed `z ∈ gBoxAll D₀ D₁`. -/
private lemma card_w_isFIPairK_box_le {k M₀ M₁ D₀ D₁ : ℕ} {δ_ang : ℝ}
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hM₁ : 1 ≤ M₁) {z : GaussianInt} (hz : z ∈ gBoxAll D₀ D₁) :
    (((gBoxPrimary M₀ M₁).filter (fun w => IsFIPairK k δ_ang w z)).card : ℝ) ≤
      ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) * (6 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1) := by
  rcases mem_gBoxAll_iff.mp hz with ⟨hz_prim, _, hz_lo, hz_hi⟩
  have hz_ne0 : z ≠ 0 := by intro h0; rw [h0] at hz_lo; simp at hz_lo; omega
  set B : ℕ := ⌊((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)⌋₊
  set S := (gBoxPrimary M₀ M₁).filter (fun w => IsFIPairK k δ_ang w z)
  have hsub : S ⊆ (Finset.Icc 1 B).biUnion (fun b₀ =>
      (gDisk M₁).filter (fun w => (w * z).im = (4 ^ k : ℤ) * (b₀ : ℤ) ^ 2)) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwB, _, _, b₀, hb₀, him⟩
    have hw_hi : w.norm ≤ (M₁ : ℤ) := (mem_gBoxPrimary_iff.mp hwB).2.2.2.2
    have hb0_le : b₀ ≤ B := by
      apply Nat.le_floor
      have him_le : ((w * z).im : ℝ) ≤ Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) := by
        have him2 : (((w * z).im : ℝ)) ^ 2 ≤ ((w * z).norm : ℝ) := by
          have : (w * z).im ^ 2 ≤ (w * z).norm := by rw [gnorm_eq]; nlinarith [sq_nonneg (w * z).re]
          exact_mod_cast this
        have hnorm_le : ((w * z).norm : ℝ) ≤ (M₁ : ℝ) * (D₁ : ℝ) := by
          rw [Zsqrtd.norm_mul]; push_cast
          exact mul_le_mul (by exact_mod_cast hw_hi) (by exact_mod_cast hz_hi)
            (by exact_mod_cast gnorm_nonneg z) (Nat.cast_nonneg M₁)
        exact Real.le_sqrt_of_sq_le (him2.trans hnorm_le)
      have h4k_ge1 : (1 : ℝ) ≤ (4 ^ k : ℝ) := by exact_mod_cast Nat.one_le_pow k 4 (by norm_num)
      have himR : ((w * z).im : ℝ) = (4 ^ k : ℝ) * (b₀ : ℝ) ^ 2 := by exact_mod_cast him
      have hsq : (b₀ : ℝ) ^ 2 ≤ Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) := by nlinarith [sq_nonneg (b₀ : ℝ)]
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (Nat.cast_nonneg b₀), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (by positivity)] at h1
      have hq : ((1 : ℝ) / 2) * ((1 : ℝ) / 2) = 1 / 4 := by norm_num
      rwa [hq] at h1
    rw [Finset.mem_biUnion]
    exact ⟨b₀, Finset.mem_Icc.mpr ⟨hb₀.pos, hb0_le⟩,
      Finset.mem_filter.mpr ⟨mem_gDisk_of_norm_le hw_hi, him⟩⟩
  have hline : ∀ c : ℤ, (((gDisk M₁).filter (fun w => (w * z).im = c)).card : ℝ) ≤
      6 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1 := by
    intro c
    have hbij : ((gDisk M₁).filter (fun w => (w * z).im = c)).card =
        ((gDisk M₁).filter (fun w => (star z * star w).im = -c)).card := by
      refine Finset.card_bij (fun w _ => w) ?_ (fun _ _ _ _ h => h) ?_
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hd, him⟩
        refine Finset.mem_filter.mpr ⟨hd, ?_⟩
        rw [gmul_im] at him ⊢; change z.re * (-w.im) + (-z.im) * w.re = -c; linarith
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hd, him⟩
        refine ⟨w, Finset.mem_filter.mpr ⟨hd, ?_⟩, rfl⟩
        rw [gmul_im] at him ⊢; change z.re * (-w.im) + (-z.im) * w.re = -c at him; linarith
    rw [hbij]
    have hsz_ne0 : star z ≠ 0 := by intro h0; exact hz_ne0 (by have := congrArg star h0; simpa using this)
    have hcl := (card_line_solutions_in_gDisk_le hsz_ne0 (-c) hM₁).2
    have hgcd1 : (Int.gcd (star z).re (star z).im : ℝ) = 1 := by
      change (Int.gcd z.re (-z.im) : ℝ) = 1
      rw [Int.gcd_neg]; exact_mod_cast hz_prim
    rw [hgcd1, mul_one, norm_star_eq] at hcl
    have hrat : Real.sqrt (M₁ : ℝ) / Real.sqrt (z.norm : ℝ) ≤ Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
      rw [Real.sqrt_div (Nat.cast_nonneg M₁)]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by exact_mod_cast hD₀))
        (Real.sqrt_le_sqrt (by exact_mod_cast hz_lo))
    have hmul6 : 6 * Real.sqrt (M₁ : ℝ) / Real.sqrt (z.norm : ℝ) ≤
        6 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hrat (by norm_num)
    linarith [hcl, hmul6]
  have h1 : (S.card : ℝ) ≤ ∑ b₀ ∈ Finset.Icc 1 B,
      (((gDisk M₁).filter (fun w => (w * z).im = (4 ^ k : ℤ) * (b₀ : ℤ) ^ 2)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc (S.card : ℝ)
      ≤ ∑ _b₀ ∈ Finset.Icc 1 B, (6 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1) :=
        h1.trans (Finset.sum_le_sum (fun b₀ _ => hline _))
    _ = (B : ℝ) * (6 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) * (6 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)

/-- Log-dominance helper: for `c > 0`, `m : ℕ`, `e > 0`, `∃ X₀ ≥ 16, ∀ x ≥ X₀, c * (log x)^m ≤ x^e`. -/
private lemma exists_log_pow_le_rpow (c : ℝ) (hc : 0 < c) (m : ℕ) (e : ℝ) (he : 0 < e) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → c * (Real.log x) ^ m ≤ x ^ e := by
  have hlim := isLittleO_log_rpow_rpow_atTop (m : ℝ) he
  rw [Asymptotics.isLittleO_iff] at hlim
  have hev := hlim (show (0 : ℝ) < 1 / c by positivity)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₁, hX₁⟩ := hev
  refine ⟨max X₁ 16, le_max_right _ _, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := (le_max_right _ _).trans hx
  have hx1 : X₁ ≤ x := (le_max_left _ _).trans hx
  have h1 := hX₁ x hx1
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nn _), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.rpow_natCast] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hc.le
  rw [← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at h2
  exact h2

/-- Helper: `2 ^ (rBonf x) ≥ (log x) ^ 138` for `x ≥ exp (exp 1)`. -/
private lemma two_pow_rBonf_ge_log_pow {x : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) :
    (Real.log x) ^ 138 ≤ (2 ^ (rBonf x) : ℝ) := by
  have hx1 : 1 < x := lt_of_lt_of_le (by
    have h1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have h2 : Real.exp 1 < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr h1
    linarith) hx
  have hlog_ge : Real.exp 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hlog_ge
  have hll_ge1 : 1 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos 1) hlog_ge
    rwa [Real.log_exp] at this
  have hr_ge : 200 * Real.log (Real.log x) ≤ (rBonf x : ℝ) := by
    unfold rBonf
    push_cast
    have hceil := Nat.le_ceil (100 * Real.log (Real.log x))
    linarith
  have hlog2_ge : (69 : ℝ) / 100 ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hexp_le : 138 * Real.log (Real.log x) ≤ (rBonf x : ℝ) * Real.log 2 := by
    calc 138 * Real.log (Real.log x)
        = (200 * Real.log (Real.log x)) * ((69 : ℝ) / 100) := by ring
      _ ≤ (rBonf x : ℝ) * Real.log 2 :=
          mul_le_mul hr_ge hlog2_ge (by norm_num) (by positivity)
  calc (Real.log x) ^ 138
      = Real.exp (138 * Real.log (Real.log x)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlog_pos]; ring_nf
    _ ≤ Real.exp ((rBonf x : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hexp_le
    _ = (2 ^ (rBonf x) : ℝ) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf

/-- Helper: `2 ^ k ≤ 2 * (log x)^24` for `k ≤ twoAdicCutoffK x` and `x ≥ exp (exp 1)`. -/
private lemma two_pow_k_le_log_24 {x : ℝ} (hx : Real.exp (Real.exp 1) ≤ x)
    {k : ℕ} (hk : k ≤ twoAdicCutoffK x) :
    (2 ^ k : ℝ) ≤ 2 * (Real.log x) ^ 24 := by
  have hlog_ge : Real.exp 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hlog_ge
  have hll_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith)
  have hkR : (k : ℝ) ≤ 24 * Real.log (Real.log x) / Real.log 2 + 1 := by
    have h1 : (k : ℝ) ≤ (twoAdicCutoffK x : ℝ) := by exact_mod_cast hk
    have h2 : (twoAdicCutoffK x : ℝ) < 24 * Real.log (Real.log x) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by positivity) (Real.log_pos (by norm_num)).le)
    linarith
  have hmul : (k : ℝ) * Real.log 2 ≤ 24 * Real.log (Real.log x) + Real.log 2 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h := mul_le_mul_of_nonneg_right hkR hlog2_pos.le
    rw [add_mul, div_mul_cancel₀ _ hlog2_pos.ne', one_mul] at h
    exact h
  calc (2 ^ k : ℝ) = Real.exp ((k : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
    _ ≤ Real.exp (24 * Real.log (Real.log x) + Real.log 2) := Real.exp_le_exp.mpr hmul
    _ = Real.exp (Real.log 2) * Real.exp (24 * Real.log (Real.log x)) := by rw [Real.exp_add]; ring
    _ = 2 * (Real.log x) ^ 24 := by
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast, Real.rpow_def_of_pos hlog_pos]
        ring_nf

/-- Helper: `(twoAdicCutoffK x + 1 : ℝ) ≤ Real.log x` for `x ≥ exp 1000`. -/
private lemma twoAdicCutoffK_succ_le_log {x : ℝ} (hx : Real.exp 1000 ≤ x) :
    ((twoAdicCutoffK x + 1 : ℕ) : ℝ) ≤ Real.log x := by
  have hlog_ge : 1000 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log x := by linarith
  have hlog1000 : Real.log 1000 ≤ 7 := by
    have h1000 : (1000 : ℝ) ≤ Real.exp 7 := by
      have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h7 : (2.7 : ℝ) ^ 7 ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) h2 7
      rw [← Real.exp_nat_mul] at h7
      norm_num at h7 ⊢
      linarith
    calc Real.log 1000 ≤ Real.log (Real.exp 7) := Real.log_le_log (by norm_num) h1000
      _ = 7 := Real.log_exp 7
  have hll_le : Real.log (Real.log x) ≤ Real.log x / 100 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.log x / 1000 by positivity)
    rw [Real.log_div hlog_pos.ne' (by norm_num)] at h1
    linarith
  have hll_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith)
  have hceil : (twoAdicCutoffK x : ℝ) < 24 * Real.log (Real.log x) / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by positivity) (Real.log_pos (by norm_num)).le)
  have hlog2_ge : (69 : ℝ) / 100 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hdiv_le : 24 * Real.log (Real.log x) / Real.log 2 ≤ 24 * (Real.log x / 100) / ((69 : ℝ) / 100) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hll_le (by norm_num)) (by norm_num) hlog2_ge
  push_cast
  linarith

/-- Pre-Cauchy-Schwarz `L¹` tail bound for `ω(d) > rBonf x` across all 2-adic layers `k ≤ K₂`:
bounded by `(1 / 32) * x^(3/4) / (log x)^20`. -/
theorem l1_omega_tail_bound :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∃ X_om : ℝ, 16 ≤ X_om ∧
        ∀ x : ℝ, X_om ≤ x →
          ∀ (D₀ D₁ M₀ M₁ : ℕ) (α β : ℕ → ℝ),
            ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
            D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
            1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
            D₁ * M₁ ≤ ⌊x⌋₊ →
            x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
            (∀ d, |α d| ≤ 1) →
            (∀ m, |β m| ≤ 1) →
            |∑ k ∈ Finset.range (twoAdicCutoffK x + 1),
              ∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
                ((fiOddInnerSumK k (1 / (Real.log x) ^ 44) D₀ D₁ α w -
                  fiOddInnerSumK k (1 / (Real.log x) ^ 44) D₀ D₁ (αClean (rBonf x) α) w) -
                 (fiSmoothInnerSumK k (1 / (Real.log x) ^ 44) D₀ D₁ α w -
                  fiSmoothInnerSumK k (1 / (Real.log x) ^ 44) D₀ D₁ (αClean (rBonf x) α) w))| ≤
              (1 / 32) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) := by
  intro δ hδ_pos hδ_le
  obtain ⟨X_dom, hXdom16, hdom⟩ := exists_log_pow_le_rpow 4 (by norm_num) 8 (2 * δ) (by linarith)
  refine ⟨max X_dom (Real.exp 1000), le_trans hXdom16 (le_max_left _ _), ?_⟩
  intro x hx D₀ D₁ M₀ M₁ α β hD₀_fl hD₀₁ hD₁_2 hD₁_hi hM₀ hM₀₁ hM₁_2 hDM hDM_lo hα hβ
  have hx_dom : X_dom ≤ x := (le_max_left _ _).trans hx
  have hx_e1000 : Real.exp 1000 ≤ x := (le_max_right _ _).trans hx
  have hx_ee : Real.exp (Real.exp 1) ≤ x := le_trans (Real.exp_le_exp.mpr (by
    have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    linarith)) hx_e1000
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1000) hx_e1000
  have hlog_ge : 1000 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx_e1000; rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log x := by linarith
  have hDM_hi_R : (D₁ : ℝ) * (M₁ : ℝ) ≤ x := by
    have h1 : (D₁ : ℝ) * (M₁ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hDM
    have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
    linarith
  have hD₀_ge1 : 1 ≤ D₀ := by
    have hx_ge1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 4 + δ) := Real.one_le_rpow (by linarith) (by linarith)
    exact le_trans (Nat.le_floor hx_ge1) hD₀_fl
  have hD₁_ge1 : 1 ≤ D₁ := le_trans hD₀_ge1 hD₀₁
  have hM₁_ge1 : 1 ≤ M₁ := le_trans hM₀ hM₀₁
  have hD₀_le_M₁ : D₀ ≤ M₁ := by
    have hD1_r : (D₁ : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ) :=
      (by exact_mod_cast hD₁_hi : (D₁ : ℝ) ≤ (⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hD1_sq : (D₁ : ℝ) ^ 2 ≤ x ^ (1 - 2 * δ) := by
      calc (D₁ : ℝ) ^ 2 ≤ (x ^ ((1 : ℝ) / 2 - δ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD1_r 2
        _ = x ^ (1 - 2 * δ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; push_cast; ring
    have hlog4 := hdom x hx_dom
    have hmul_x : x ^ (1 - 2 * δ) * x ^ (2 * δ) = x := by
      rw [← Real.rpow_add hx_pos]; simp
    have hD1_le_M0 : (D₁ : ℝ) ≤ (M₀ : ℝ) := by
      have hstep1 : (D₁ : ℝ) ^ 2 * (4 * (Real.log x) ^ 8) ≤ x := by
        calc (D₁ : ℝ) ^ 2 * (4 * (Real.log x) ^ 8)
            ≤ x ^ (1 - 2 * δ) * x ^ (2 * δ) := mul_le_mul hD1_sq hlog4 (by positivity) (by positivity)
          _ = x := hmul_x
      have hstep2 : x ≤ 2 * (Real.log x) ^ 8 * ((D₀ : ℝ) * (M₀ : ℝ)) := by
        rwa [div_le_iff₀ (by positivity), mul_comm] at hDM_lo
      have hstep3 : (D₀ : ℝ) * (M₀ : ℝ) ≤ (D₁ : ℝ) * (M₀ : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hD₀₁) (Nat.cast_nonneg M₀)
      have hprod : (D₁ : ℝ) * (D₁ : ℝ) ≤ (D₁ : ℝ) * (M₀ : ℝ) := by
        have hpos8 : 0 < (Real.log x) ^ 8 := pow_pos hlog_pos 8
        nlinarith [sq_nonneg (D₁ : ℝ)]
      exact le_of_mul_le_mul_left hprod (by exact_mod_cast hD₁_ge1)
    have : (D₀ : ℝ) ≤ (M₁ : ℝ) := le_trans (by exact_mod_cast hD₀₁) (le_trans hD1_le_M0 (by exact_mod_cast hM₀₁))
    exact_mod_cast this
  set δ_ang : ℝ := 1 / (Real.log x) ^ 44
  set r : ℕ := rBonf x
  set BadD := (Finset.Icc 1 D₁).filter (fun d => r < d.primeFactors.card)
  -- Key Markov bound on `∑_{d ∈ BadD} τ(d)`!
  have hbad_sum : ∑ d ∈ BadD, (d.divisors.card : ℝ) ≤ (D₁ : ℝ) * (2 * Real.log x) ^ 3 / (Real.log x) ^ 138 := by
    have hD1_le_x : (D₁ : ℝ) ≤ x := by
      have h1 : (D₁ : ℝ) * 1 ≤ (D₁ : ℝ) * (M₁ : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hM₁_ge1) (Nat.cast_nonneg D₁)
      linarith
    have hlogD1 : Real.log (D₁ : ℝ) + 1 ≤ 2 * Real.log x := by
      have h1 := Real.log_le_log (by exact_mod_cast hD₁_ge1) hD1_le_x
      linarith
    have h2r := two_pow_rBonf_ge_log_pow hx_ee
    calc ∑ d ∈ BadD, (d.divisors.card : ℝ)
        ≤ (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 3 / (2 ^ r : ℝ) := sum_divisors_bad_omega_le hD₁_ge1
      _ ≤ (D₁ : ℝ) * (2 * Real.log x) ^ 3 / (Real.log x) ^ 138 :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
              have : 0 ≤ Real.log (D₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hD₁_ge1)
              linarith) hlogD1 3) (Nat.cast_nonneg D₁))
            (by positivity) h2r
  -- Per-layer bound for `k ≤ twoAdicCutoffK x`
  have hlayer : ∀ k ∈ Finset.range (twoAdicCutoffK x + 1),
      |∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
        ((fiOddInnerSumK k δ_ang D₀ D₁ α w - fiOddInnerSumK k δ_ang D₀ D₁ (αClean r α) w) -
         (fiSmoothInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ (αClean r α) w))| ≤
      (1 / 32) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21) := by
    intro k hk
    have hk_le : k ≤ twoAdicCutoffK x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h2k_le : (2 ^ k : ℝ) ≤ 2 * (Real.log x) ^ 24 := two_pow_k_le_log_24 hx_ee hk_le
    -- Part A: Odd sum difference
    have hOdd_bd : ∑ w ∈ gBoxPrimary M₀ M₁,
        |fiOddInnerSumK k δ_ang D₀ D₁ α w - fiOddInnerSumK k δ_ang D₀ D₁ (αClean r α) w| ≤
        (1 / 64) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21) := by
      have hpt : ∀ w ∈ gBoxPrimary M₀ M₁,
          |fiOddInnerSumK k δ_ang D₀ D₁ α w - fiOddInnerSumK k δ_ang D₀ D₁ (αClean r α) w| ≤
          ∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => r < z.norm.toNat.primeFactors.card),
            if IsFIPairK k δ_ang w z then (1 : ℝ) else 0 := by
        intro w _
        unfold fiOddInnerSumK
        rw [← Finset.sum_sub_distrib]
        calc |∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsFIPairK k δ_ang w z),
                (α z.norm.toNat - αClean r α z.norm.toNat)|
            ≤ ∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsFIPairK k δ_ang w z),
                |α z.norm.toNat - αClean r α z.norm.toNat| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ z ∈ gBoxAll D₀ D₁,
                if IsFIPairK k δ_ang w z ∧ r < z.norm.toNat.primeFactors.card then (1 : ℝ) else 0 := by
              rw [Finset.sum_filter]
              refine Finset.sum_le_sum (fun z _ => ?_)
              rw [αClean_sub_eq]
              by_cases h1 : IsFIPairK k δ_ang w z <;> by_cases h2 : r < z.norm.toNat.primeFactors.card
              · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]; exact hα _
              · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]; simp
              · rw [if_neg h1, if_neg (fun h => h1 h.1)]
              · rw [if_neg h1, if_neg (fun h => h1 h.1)]
          _ = ∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => r < z.norm.toNat.primeFactors.card),
                if IsFIPairK k δ_ang w z then (1 : ℝ) else 0 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl (fun z _ => ?_)
              by_cases h1 : IsFIPairK k δ_ang w z <;> by_cases h2 : r < z.norm.toNat.primeFactors.card <;>
                simp [h1, h2]
      have hcard_z : (((gBoxAll D₀ D₁).filter (fun z => r < z.norm.toNat.primeFactors.card)).card : ℝ) ≤
          4 * ∑ d ∈ BadD, (d.divisors.card : ℝ) := by
        set BadZ := (gBoxAll D₀ D₁).filter (fun z => r < z.norm.toNat.primeFactors.card)
        have hfib : (BadZ.card : ℝ) = ∑ d ∈ BadD, ((BadZ.filter (fun z => z.norm.toNat = d)).card : ℝ) := by
          have hnat : BadZ.card = ∑ d ∈ BadD, (BadZ.filter (fun z => z.norm.toNat = d)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext z
              simp only [Finset.mem_biUnion, Finset.mem_filter, BadZ, BadD, Finset.mem_Icc]
              constructor
              · rintro ⟨hzB, hrom⟩
                rcases mem_gBoxAll_iff.mp hzB with ⟨_, _, hlo, hhi⟩
                have hnn := gnorm_nonneg z
                refine ⟨z.norm.toNat, ⟨⟨by omega, by omega⟩, hrom⟩, ⟨hzB, hrom⟩, rfl⟩
              · rintro ⟨_, _, ⟨hzB, hrom⟩, _⟩; exact ⟨hzB, hrom⟩
            · intro d₁ _ d₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro z h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          exact_mod_cast hnat
        rw [hfib, Finset.mul_sum]
        refine Finset.sum_le_sum (fun d hd => ?_)
        by_cases hodd : Odd d
        · have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
          have hsub : BadZ.filter (fun z => z.norm.toNat = d) ⊆ (gBoxAll D₀ D₁).filter (fun z => z.norm.toNat = d) :=
            fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1,
              (Finset.mem_filter.mp hz).2⟩
          exact_mod_cast (Finset.card_le_card hsub).trans (card_gBoxAll_norm_eq_le hd1 hodd)
        · have hemp : BadZ.filter (fun z => z.norm.toNat = d) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro z hz
            have hzB := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
            have hz_odd := (mem_gBoxAll_iff.mp hzB).2.1
            have hz_eq := (Finset.mem_filter.mp hz).2
            have hnn := gnorm_nonneg z
            rcases hz_odd with ⟨t, ht⟩
            exact hodd ⟨t.toNat, by omega⟩
          rw [hemp, Finset.card_empty]; positivity
      have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
        rw [Real.one_le_sqrt, one_le_div (by exact_mod_cast hD₀_ge1)]; exact_mod_cast hD₀_le_M₁
      have hD1_div_D0 : Real.sqrt ((D₁ : ℝ) / (D₀ : ℝ)) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by exact_mod_cast hD₀_ge1)]
        have : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁_2
        linarith
      have hpow_prod : (D₁ : ℝ) * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) ≤
          2 * x ^ ((3 : ℝ) / 4) := by
        have hM1p : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁_ge1
        have hD1p : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁_ge1
        have hD0p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀_ge1
        have hid : (D₁ : ℝ) * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) =
            ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((3 : ℝ) / 4) * Real.sqrt ((D₁ : ℝ) / (D₀ : ℝ)) := by
          rw [Real.sqrt_div hM1p.le, Real.sqrt_div hD1p.le]
          have h1 : (D₁ : ℝ) * Real.sqrt (M₁ : ℝ) = Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) * Real.sqrt (D₁ : ℝ) := by
            rw [Real.sqrt_mul hM1p.le]; ring_nf; rw [Real.sq_sqrt hD1p.le]; ring
          have h2 : Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) * ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) =
              ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((3 : ℝ) / 4) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add (mul_pos hM1p hD1p)]; congr 1; norm_num
          calc (D₁ : ℝ) * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) * (Real.sqrt (M₁ : ℝ) / Real.sqrt (D₀ : ℝ)))
              = ((D₁ : ℝ) * Real.sqrt (M₁ : ℝ)) * ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / Real.sqrt (D₀ : ℝ) := by ring
            _ = (Real.sqrt ((M₁ : ℝ) * (D₁ : ℝ)) * ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4)) *
                  (Real.sqrt (D₁ : ℝ) / Real.sqrt (D₀ : ℝ)) := by rw [h1]; ring
            _ = ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((3 : ℝ) / 4) * (Real.sqrt (D₁ : ℝ) / Real.sqrt (D₀ : ℝ)) := by rw [h2]
        rw [hid]
        have hMD34 : ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((3 : ℝ) / 4) ≤ x ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        calc ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((3 : ℝ) / 4) * Real.sqrt ((D₁ : ℝ) / (D₀ : ℝ))
            ≤ x ^ ((3 : ℝ) / 4) * 2 := mul_le_mul hMD34 hD1_div_D0 (Real.sqrt_nonneg _) (by positivity)
          _ = 2 * x ^ ((3 : ℝ) / 4) := by ring
      calc ∑ w ∈ gBoxPrimary M₀ M₁,
              |fiOddInnerSumK k δ_ang D₀ D₁ α w - fiOddInnerSumK k δ_ang D₀ D₁ (αClean r α) w|
          ≤ ∑ w ∈ gBoxPrimary M₀ M₁,
              ∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => r < z.norm.toNat.primeFactors.card),
                if IsFIPairK k δ_ang w z then (1 : ℝ) else 0 := Finset.sum_le_sum hpt
        _ = ∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => r < z.norm.toNat.primeFactors.card),
              (((gBoxPrimary M₀ M₁).filter (fun w => IsFIPairK k δ_ang w z)).card : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun z _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ _z ∈ (gBoxAll D₀ D₁).filter (fun z => r < z.norm.toNat.primeFactors.card),
              (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) * (7 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)))) := by
            refine Finset.sum_le_sum (fun z hz => ?_)
            have h1 := card_w_isFIPairK_box_le (k := k) (δ_ang := δ_ang) (M₀ := M₀) hD₀_ge1 hD₀₁ hM₁_ge1
              (Finset.mem_filter.mp hz).1
            have h7 : 6 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) + 1 ≤ 7 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by linarith
            exact h1.trans (mul_le_mul_of_nonneg_left h7 (by positivity))
        _ = (((gBoxAll D₀ D₁).filter (fun z => r < z.norm.toNat.primeFactors.card)).card : ℝ) *
              (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) * (7 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * ((D₁ : ℝ) * (2 * Real.log x) ^ 3 / (Real.log x) ^ 138)) *
              (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) * (7 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)))) :=
            mul_le_mul_of_nonneg_right (hcard_z.trans (mul_le_mul_of_nonneg_left hbad_sum (by norm_num)))
              (by positivity)
        _ = (224 / (Real.log x) ^ 135) *
              ((D₁ : ℝ) * (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)))) := by
            field_simp [hlog_pos.ne']; ring
        _ ≤ (224 / (Real.log x) ^ 135) * (2 * x ^ ((3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hpow_prod (by positivity)
        _ ≤ (1 / 64) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21) := by
            have hL : (64 * 448 : ℝ) ≤ (Real.log x) ^ 114 := by
              have h1 : (1000 : ℝ) ^ 2 ≤ (Real.log x) ^ 2 := pow_le_pow_left₀ (by norm_num) hlog_ge 2
              have h2 : (Real.log x) ^ 2 ≤ (Real.log x) ^ 114 := pow_le_pow_right₀ (by linarith) (by norm_num)
              linarith
            have hdiv : 448 / (Real.log x) ^ 135 ≤ (1 / 64) / (Real.log x) ^ 21 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              calc 448 * (Real.log x) ^ 21 = (1 / 64) * ((64 * 448) * (Real.log x) ^ 21) := by ring
                _ ≤ (1 / 64) * ((Real.log x) ^ 114 * (Real.log x) ^ 21) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL (by positivity)) (by norm_num)
                _ = 1 / 64 * (Real.log x) ^ 135 := by ring
            calc (224 / (Real.log x) ^ 135) * (2 * x ^ ((3 : ℝ) / 4))
                = (448 / (Real.log x) ^ 135) * x ^ ((3 : ℝ) / 4) := by ring
              _ ≤ ((1 / 64) / (Real.log x) ^ 21) * x ^ ((3 : ℝ) / 4) :=
                  mul_le_mul_of_nonneg_right hdiv (by positivity)
              _ = (1 / 64) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21) := by ring
    -- Part B: Smooth sum difference
    have hSmooth_bd : ∑ w ∈ gBoxPrimary M₀ M₁,
        |fiSmoothInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ (αClean r α) w| ≤
        (1 / 64) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21) := by
      have hcard_z : (((gBoxAll D₀ D₁).filter (fun z => r < z.norm.toNat.primeFactors.card)).card : ℝ) ≤
          4 * ((D₁ : ℝ) * (2 * Real.log x) ^ 3 / (Real.log x) ^ 138) := by
        set BadZ := (gBoxAll D₀ D₁).filter (fun z => r < z.norm.toNat.primeFactors.card)
        have hfib : (BadZ.card : ℝ) = ∑ d ∈ BadD, ((BadZ.filter (fun z => z.norm.toNat = d)).card : ℝ) := by
          have hnat : BadZ.card = ∑ d ∈ BadD, (BadZ.filter (fun z => z.norm.toNat = d)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext z
              simp only [Finset.mem_biUnion, Finset.mem_filter, BadZ, BadD, Finset.mem_Icc]
              constructor
              · rintro ⟨hzB, hrom⟩
                rcases mem_gBoxAll_iff.mp hzB with ⟨_, _, hlo, hhi⟩
                have hnn := gnorm_nonneg z
                refine ⟨z.norm.toNat, ⟨⟨by omega, by omega⟩, hrom⟩, ⟨hzB, hrom⟩, rfl⟩
              · rintro ⟨_, _, ⟨hzB, hrom⟩, _⟩; exact ⟨hzB, hrom⟩
            · intro d₁ _ d₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro z h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          exact_mod_cast hnat
        have h4 : (BadZ.card : ℝ) ≤ 4 * ∑ d ∈ BadD, (d.divisors.card : ℝ) := by
          rw [hfib, Finset.mul_sum]
          refine Finset.sum_le_sum (fun d hd => ?_)
          by_cases hodd : Odd d
          · have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
            have hsub : BadZ.filter (fun z => z.norm.toNat = d) ⊆ (gBoxAll D₀ D₁).filter (fun z => z.norm.toNat = d) :=
              fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1,
                (Finset.mem_filter.mp hz).2⟩
            exact_mod_cast (Finset.card_le_card hsub).trans (card_gBoxAll_norm_eq_le hd1 hodd)
          · have hemp : BadZ.filter (fun z => z.norm.toNat = d) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
              have hzB := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
              have hz_odd := (mem_gBoxAll_iff.mp hzB).2.1
              have hz_eq := (Finset.mem_filter.mp hz).2
              have hnn := gnorm_nonneg z
              rcases hz_odd with ⟨t, ht⟩; exact hodd ⟨t.toNat, by omega⟩
            rw [hemp, Finset.card_empty]; positivity
        exact h4.trans (mul_le_mul_of_nonneg_left hbad_sum (by norm_num))
      have hterm_le : ∀ w ∈ gBoxPrimary M₀ M₁, ∀ z ∈ gBoxAll D₀ D₁, IsCompPairK k δ_ang w z →
          (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z).im : ℝ) ≤
            4 * (Real.log x) ^ 46 / ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := by
        intro w hw z hz hcomp
        have hw_lo : (M₀ : ℝ) ≤ (w.norm : ℝ) := by exact_mod_cast (mem_gBoxPrimary_iff.mp hw).2.2.2.1
        have hz_lo : (D₀ : ℝ) ≤ (z.norm : ℝ) := by exact_mod_cast (mem_gBoxAll_iff.mp hz).2.2.1
        have hnorm_ge : (M₀ : ℝ) * (D₀ : ℝ) ≤ ((w * z).norm : ℝ) := by
          rw [Zsqrtd.norm_mul]; push_cast
          exact mul_le_mul hw_lo hz_lo (Nat.cast_nonneg D₀) (by exact_mod_cast gnorm_nonneg w)
        have him_ge : δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ)) ≤ ((w * z).im : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm_ge) (by positivity)) hcomp.2.1
        have hsq_ge : (1 / (Real.log x) ^ 22) * ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) ≤
            Real.sqrt ((w * z).im : ℝ) := by
          have h1 := Real.sqrt_le_sqrt him_ge
          rw [Real.sqrt_mul (by positivity)] at h1
          have hsqd : Real.sqrt δ_ang = 1 / (Real.log x) ^ 22 := by
            dsimp only [δ_ang]
            rw [Real.sqrt_div (by norm_num), Real.sqrt_one,
                show (Real.log x) ^ 44 = ((Real.log x) ^ 22) ^ 2 by ring, Real.sqrt_sq (by positivity)]
          have hsq4 : Real.sqrt (Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ))) = ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
            congr 1; norm_num
          rwa [hsqd, hsq4] at h1
        have hpos_lo : 0 < (1 / (Real.log x) ^ 22) * ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := by
          have hM0p : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
          have hD0p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀_ge1
          positivity
        calc (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z).im : ℝ)
            ≤ (2 * (2 * (Real.log x) ^ 24)) /
                ((1 / (Real.log x) ^ 22) * ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2k_le (by norm_num)) hpos_lo hsq_ge
          _ = 4 * (Real.log x) ^ 46 / ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := by
              field_simp [hlog_pos.ne']; ring
      have hW_card : ((gBoxPrimary M₀ M₁).card : ℝ) ≤ 9 * (M₁ : ℝ) := by
        exact_mod_cast card_gBoxPrimary_le hM₁_ge1
      have hMD_ratio : (M₁ : ℝ) * (D₁ : ℝ) / ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) ≤
          2 * x ^ ((3 : ℝ) / 4) := by
        have hM0_ge : (M₁ : ℝ) / 2 ≤ (M₀ : ℝ) := by
          have : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁_2
          linarith
        have hD0_ge : (D₁ : ℝ) / 2 ≤ (D₀ : ℝ) := by
          have : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁_2
          linarith
        have hMD0_ge : (M₁ : ℝ) * (D₁ : ℝ) / 4 ≤ (M₀ : ℝ) * (D₀ : ℝ) := by
          have := mul_le_mul hM0_ge hD0_ge (by positivity) (Nat.cast_nonneg M₀); linarith
        have h4q : ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / 2 ≤ ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := by
          have h1 := Real.rpow_le_rpow (by positivity) hMD0_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [Real.div_rpow (by positivity) (by norm_num)] at h1
          have h4_le : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
            rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 4),
                ← Real.rpow_mul (by norm_num)]; norm_num
          have h2 : ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / 2 ≤
              ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / (4 : ℝ) ^ ((1 : ℝ) / 4) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h4_le
          linarith
        have hMDp : (0 : ℝ) < (M₁ : ℝ) * (D₁ : ℝ) := by
          have : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁_ge1
          have : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁_ge1
          positivity
        calc (M₁ : ℝ) * (D₁ : ℝ) / ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)
            ≤ (M₁ : ℝ) * (D₁ : ℝ) / (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / 2) :=
              div_le_div_of_nonneg_left hMDp.le (by positivity) h4q
          _ = 2 * ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((3 : ℝ) / 4) := by
              set A : ℝ := (M₁ : ℝ) * (D₁ : ℝ)
              have hsp : A ^ ((3 : ℝ) / 4) * A ^ ((1 : ℝ) / 4) = A := by
                rw [← Real.rpow_add hMDp, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one]
              have hq_pos : 0 < A ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hMDp _
              rw [div_div_eq_mul_div, div_eq_iff hq_pos.ne']
              calc A * 2 = 2 * A := by ring
                _ = 2 * (A ^ ((3 : ℝ) / 4) * A ^ ((1 : ℝ) / 4)) := by rw [hsp]
                _ = 2 * A ^ ((3 : ℝ) / 4) * A ^ ((1 : ℝ) / 4) := by ring
          _ ≤ 2 * x ^ ((3 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)) (by norm_num)
      calc ∑ w ∈ gBoxPrimary M₀ M₁,
              |fiSmoothInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ (αClean r α) w|
          ≤ ∑ w ∈ gBoxPrimary M₀ M₁,
              ∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => r < z.norm.toNat.primeFactors.card),
                4 * (Real.log x) ^ 46 / ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := by
            refine Finset.sum_le_sum (fun w hw => ?_)
            unfold fiSmoothInnerSumK
            rw [← Finset.sum_sub_distrib]
            calc |∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsCompPairK k δ_ang w z),
                    (α z.norm.toNat * (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z).im : ℝ) -
                     αClean r α z.norm.toNat * (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z).im : ℝ))|
                ≤ ∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsCompPairK k δ_ang w z),
                    |α z.norm.toNat - αClean r α z.norm.toNat| * ((2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z).im : ℝ)) := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun z _ => ?_))
                  have hrew : α z.norm.toNat * (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z).im : ℝ) -
                      αClean r α z.norm.toNat * (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z).im : ℝ) =
                      (α z.norm.toNat - αClean r α z.norm.toNat) *
                        ((2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z).im : ℝ)) := by ring
                  rw [hrew, abs_mul, abs_of_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _))]
              _ ≤ ∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => r < z.norm.toNat.primeFactors.card),
                    4 * (Real.log x) ^ 46 / ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := by
                  rw [Finset.sum_filter, Finset.sum_filter]
                  refine Finset.sum_le_sum (fun z hz => ?_)
                  rw [αClean_sub_eq]
                  by_cases h1 : IsCompPairK k δ_ang w z <;> by_cases h2 : r < z.norm.toNat.primeFactors.card
                  · rw [if_pos h1, if_pos h2, if_pos h2]
                    exact (mul_le_mul_of_nonneg_right (hα _) (by positivity)).trans
                      (by rw [one_mul]; exact hterm_le w hw z hz h1)
                  · rw [if_pos h1, if_neg h2, if_neg h2]; simp
                  · rw [if_neg h1, if_pos h2]; positivity
                  · rw [if_neg h1, if_neg h2]
        _ = ((gBoxPrimary M₀ M₁).card : ℝ) *
              ((((gBoxAll D₀ D₁).filter (fun z => r < z.norm.toNat.primeFactors.card)).card : ℝ) *
                (4 * (Real.log x) ^ 46 / ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4))) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (9 * (M₁ : ℝ)) *
              ((4 * ((D₁ : ℝ) * (2 * Real.log x) ^ 3 / (Real.log x) ^ 138)) *
                (4 * (Real.log x) ^ 46 / ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4))) :=
            mul_le_mul hW_card (mul_le_mul_of_nonneg_right hcard_z (by positivity))
              (by positivity) (by positivity)
        _ = (1152 / (Real.log x) ^ 89) *
              ((M₁ : ℝ) * (D₁ : ℝ) / ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) := by
            field_simp [hlog_pos.ne']; ring
        _ ≤ (1152 / (Real.log x) ^ 89) * (2 * x ^ ((3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hMD_ratio (by positivity)
        _ ≤ (1 / 64) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21) := by
            have hL : (64 * 2304 : ℝ) ≤ (Real.log x) ^ 68 := by
              have h1 : (1000 : ℝ) ^ 2 ≤ (Real.log x) ^ 2 := pow_le_pow_left₀ (by norm_num) hlog_ge 2
              have h2 : (Real.log x) ^ 2 ≤ (Real.log x) ^ 68 := pow_le_pow_right₀ (by linarith) (by norm_num)
              linarith
            have hdiv : 2304 / (Real.log x) ^ 89 ≤ (1 / 64) / (Real.log x) ^ 21 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              calc 2304 * (Real.log x) ^ 21 = (1 / 64) * ((64 * 2304) * (Real.log x) ^ 21) := by ring
                _ ≤ (1 / 64) * ((Real.log x) ^ 68 * (Real.log x) ^ 21) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL (by positivity)) (by norm_num)
                _ = 1 / 64 * (Real.log x) ^ 89 := by ring
            calc (1152 / (Real.log x) ^ 89) * (2 * x ^ ((3 : ℝ) / 4))
                = (2304 / (Real.log x) ^ 89) * x ^ ((3 : ℝ) / 4) := by ring
              _ ≤ ((1 / 64) / (Real.log x) ^ 21) * x ^ ((3 : ℝ) / 4) :=
                  mul_le_mul_of_nonneg_right hdiv (by positivity)
              _ = (1 / 64) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21) := by ring
    calc |∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
            ((fiOddInnerSumK k δ_ang D₀ D₁ α w - fiOddInnerSumK k δ_ang D₀ D₁ (αClean r α) w) -
             (fiSmoothInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ (αClean r α) w))|
        ≤ ∑ w ∈ gBoxPrimary M₀ M₁,
            |β w.norm.toNat *
              ((fiOddInnerSumK k δ_ang D₀ D₁ α w - fiOddInnerSumK k δ_ang D₀ D₁ (αClean r α) w) -
               (fiSmoothInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ (αClean r α) w))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w ∈ gBoxPrimary M₀ M₁,
            (|fiOddInnerSumK k δ_ang D₀ D₁ α w - fiOddInnerSumK k δ_ang D₀ D₁ (αClean r α) w| +
             |fiSmoothInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ (αClean r α) w|) := by
          refine Finset.sum_le_sum (fun w _ => ?_)
          rw [abs_mul]
          calc |β w.norm.toNat| * |_ - _|
              ≤ 1 * |_ - _| := mul_le_mul_of_nonneg_right (hβ _) (abs_nonneg _)
            _ = |_ - _| := one_mul _
            _ ≤ |_| + |_| := abs_sub _ _
      _ = (∑ w ∈ gBoxPrimary M₀ M₁, |fiOddInnerSumK k δ_ang D₀ D₁ α w - fiOddInnerSumK k δ_ang D₀ D₁ (αClean r α) w|) +
          (∑ w ∈ gBoxPrimary M₀ M₁, |fiSmoothInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ (αClean r α) w|) :=
          Finset.sum_add_distrib
      _ ≤ (1 / 32) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21) := by linarith
  have hK_le : ((twoAdicCutoffK x + 1 : ℕ) : ℝ) ≤ Real.log x := twoAdicCutoffK_succ_le_log hx_e1000
  calc |∑ k ∈ Finset.range (twoAdicCutoffK x + 1), _|
      ≤ ∑ k ∈ Finset.range (twoAdicCutoffK x + 1), |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (twoAdicCutoffK x + 1), ((1 / 32) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21)) :=
        Finset.sum_le_sum hlayer
    _ = ((twoAdicCutoffK x + 1 : ℕ) : ℝ) * ((1 / 32) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ Real.log x * ((1 / 32) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21)) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ = (1 / 32) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) := by
        field_simp [hlog_pos.ne']

/-- Pre-Cauchy-Schwarz `L¹` tail bound for large common primes `p > P0Clean x = ⌊(log x)^100⌋₊`
across all 2-adic layers `k ≤ K₂`: bounded by `(1 / 32) * x^(3/4) / (log x)^20`. -/
theorem l1_large_prime_tail_bound :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∃ X_pr : ℝ, 16 ≤ X_pr ∧
        ∀ x : ℝ, X_pr ≤ x →
          ∀ (D₀ D₁ M₀ M₁ : ℕ) (α β : ℕ → ℝ),
            ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
            D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
            1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
            D₁ * M₁ ≤ ⌊x⌋₊ →
            x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
            (∀ d, |α d| ≤ 1) →
            (∀ m, |β m| ≤ 1) →
            |∑ k ∈ Finset.range (twoAdicCutoffK x + 1),
              ∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
                ((fiOddInnerSumK k (1 / (Real.log x) ^ 44) D₀ D₁ α w -
                  fiOddInnerSumKClean (P0Clean x) k (1 / (Real.log x) ^ 44) D₀ D₁ α w) -
                 (fiSmoothInnerSumK k (1 / (Real.log x) ^ 44) D₀ D₁ α w -
                  fiSmoothInnerSumKClean (P0Clean x) k (1 / (Real.log x) ^ 44) D₀ D₁ α w))| ≤
              (1 / 32) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) := by
  intro δ hδ_pos hδ_le
  obtain ⟨X_dom, hXdom16, hdom⟩ := exists_log_pow_le_rpow 4 (by norm_num) 8 (2 * δ) (by linarith)
  refine ⟨max X_dom (Real.exp 1000), le_trans hXdom16 (le_max_left _ _), ?_⟩
  intro x hx D₀ D₁ M₀ M₁ α β hD₀_fl hD₀₁ hD₁_2 hD₁_hi hM₀ hM₀₁ hM₁_2 hDM hDM_lo hα hβ
  have hx_dom : X_dom ≤ x := (le_max_left _ _).trans hx
  have hx_e1000 : Real.exp 1000 ≤ x := (le_max_right _ _).trans hx
  have hx_ee : Real.exp (Real.exp 1) ≤ x := le_trans (Real.exp_le_exp.mpr (by
    have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    linarith)) hx_e1000
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1000) hx_e1000
  have hlog_ge : 1000 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx_e1000; rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log x := by linarith
  have hDM_hi_R : (D₁ : ℝ) * (M₁ : ℝ) ≤ x := by
    have h1 : (D₁ : ℝ) * (M₁ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hDM
    have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
    linarith
  have hD₀_ge1 : 1 ≤ D₀ := by
    have hx_ge1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 4 + δ) := Real.one_le_rpow (by linarith) (by linarith)
    exact le_trans (Nat.le_floor hx_ge1) hD₀_fl
  have hD₁_ge1 : 1 ≤ D₁ := le_trans hD₀_ge1 hD₀₁
  have hM₁_ge1 : 1 ≤ M₁ := le_trans hM₀ hM₀₁
  have hD₁_le_M₁ : D₁ ≤ M₁ := by
    have hD1_r : (D₁ : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ) :=
      (by exact_mod_cast hD₁_hi : (D₁ : ℝ) ≤ (⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hD1_sq : (D₁ : ℝ) ^ 2 ≤ x ^ (1 - 2 * δ) := by
      calc (D₁ : ℝ) ^ 2 ≤ (x ^ ((1 : ℝ) / 2 - δ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD1_r 2
        _ = x ^ (1 - 2 * δ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; push_cast; ring
    have hlog4 := hdom x hx_dom
    have hmul_x : x ^ (1 - 2 * δ) * x ^ (2 * δ) = x := by rw [← Real.rpow_add hx_pos]; simp
    have hstep1 : (D₁ : ℝ) ^ 2 * (4 * (Real.log x) ^ 8) ≤ x := by
      calc (D₁ : ℝ) ^ 2 * (4 * (Real.log x) ^ 8)
          ≤ x ^ (1 - 2 * δ) * x ^ (2 * δ) := mul_le_mul hD1_sq hlog4 (by positivity) (by positivity)
        _ = x := hmul_x
    have hstep2 : x ≤ 2 * (Real.log x) ^ 8 * ((D₀ : ℝ) * (M₀ : ℝ)) := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at hDM_lo
    have hstep3 : (D₀ : ℝ) * (M₀ : ℝ) ≤ (D₁ : ℝ) * (M₀ : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hD₀₁) (Nat.cast_nonneg M₀)
    have hprod : (D₁ : ℝ) * (D₁ : ℝ) ≤ (D₁ : ℝ) * (M₀ : ℝ) := by
      have hpos8 : 0 < (Real.log x) ^ 8 := pow_pos hlog_pos 8
      nlinarith [sq_nonneg (D₁ : ℝ)]
    have hD1_le_M0 : (D₁ : ℝ) ≤ (M₀ : ℝ) := le_of_mul_le_mul_left hprod (by exact_mod_cast hD₁_ge1)
    have hD1_le_M1_R : (D₁ : ℝ) ≤ (M₁ : ℝ) := le_trans hD1_le_M0 (by exact_mod_cast hM₀₁)
    exact_mod_cast hD1_le_M1_R
  have hD₀_le_M₁ : D₀ ≤ M₁ := le_trans hD₀₁ hD₁_le_M₁
  set P₀ : ℕ := P0Clean x
  set L100 : ℝ := ((Real.log x) ^ 10) ^ 10
  have hL100_pos : 0 < L100 := by positivity
  have hL100_ge4 : (4 : ℝ) ≤ L100 := by
    have h1 : (4 : ℝ) ≤ (Real.log x) ^ 10 := by
      have hlog4 : (4 : ℝ) ≤ Real.log x := by linarith
      calc (4 : ℝ) = 4 ^ 1 := (pow_one _).symm
        _ ≤ 4 ^ 10 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ (Real.log x) ^ 10 := pow_le_pow_left₀ (by norm_num) hlog4 10
    calc (4 : ℝ) = 4 ^ 1 := (pow_one _).symm
      _ ≤ 4 ^ 10 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ ((Real.log x) ^ 10) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
  have hP0_ge : L100 / 2 ≤ (P₀ : ℝ) := by
    have hgt : L100 < (P₀ : ℝ) + 1 := Nat.lt_floor_add_one L100
    linarith
  have hP0_pos : 1 ≤ P₀ := by
    have : (1 : ℝ) ≤ (P₀ : ℝ) := by linarith
    exact_mod_cast this
  have hP0_ge2 : 2 ≤ P₀ := by
    have : (2 : ℝ) ≤ (P₀ : ℝ) := by linarith
    exact_mod_cast this
  set δ_ang : ℝ := 1 / (Real.log x) ^ 44
  set PBig := (Finset.Icc (P₀ + 1) D₁).filter Nat.Prime
  have hinv_sq : ∑ p ∈ PBig, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 / L100 := by
    have h1 : ∑ p ∈ PBig, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ ∑ n ∈ Finset.Icc (P₀ + 1) D₁, (1 : ℝ) / ((n : ℝ) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    have h2 := sum_inv_sq_tail_le (N := D₁) hP0_pos
    have h3 : (1 : ℝ) / (P₀ : ℝ) ≤ 2 / L100 := by
      rw [div_le_div_iff₀ (by exact_mod_cast hP0_pos) hL100_pos]
      linarith
    exact h1.trans (h2.trans h3)
  have hD1_div_D0 : Real.sqrt ((D₁ : ℝ) / (D₀ : ℝ)) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by exact_mod_cast hD₀_ge1)]
    have : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁_2
    linarith
  have hMD34 : ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((3 : ℝ) / 4) ≤ x ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hMD_ratio : (M₁ : ℝ) * (D₁ : ℝ) / ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) ≤ 2 * x ^ ((3 : ℝ) / 4) := by
    have hM0_ge : (M₁ : ℝ) / 2 ≤ (M₀ : ℝ) := by
      have : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁_2
      linarith
    have hD0_ge : (D₁ : ℝ) / 2 ≤ (D₀ : ℝ) := by
      have : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁_2
      linarith
    have hMD0_ge : (M₁ : ℝ) * (D₁ : ℝ) / 4 ≤ (M₀ : ℝ) * (D₀ : ℝ) := by
      have := mul_le_mul hM0_ge hD0_ge (by positivity) (Nat.cast_nonneg M₀); linarith
    have h4q : ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / 2 ≤ ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := by
      have h1 := Real.rpow_le_rpow (by positivity) hMD0_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [Real.div_rpow (by positivity) (by norm_num)] at h1
      have h4_le : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
        rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 4),
            ← Real.rpow_mul (by norm_num)]; norm_num
      have h2 : ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / 2 ≤
          ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / (4 : ℝ) ^ ((1 : ℝ) / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h4_le
      linarith
    have hMDp : (0 : ℝ) < (M₁ : ℝ) * (D₁ : ℝ) := by
      have : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁_ge1
      have : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁_ge1
      positivity
    calc (M₁ : ℝ) * (D₁ : ℝ) / ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)
        ≤ (M₁ : ℝ) * (D₁ : ℝ) / (((M₁ : ℝ) * (D₁ : ℝ)) ^ ((1 : ℝ) / 4) / 2) :=
          div_le_div_of_nonneg_left hMDp.le (by positivity) h4q
      _ = 2 * ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((3 : ℝ) / 4) := by
          set A : ℝ := (M₁ : ℝ) * (D₁ : ℝ)
          have hsp : A ^ ((3 : ℝ) / 4) * A ^ ((1 : ℝ) / 4) = A := by
            rw [← Real.rpow_add hMDp, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one]
          have hq_pos : 0 < A ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hMDp _
          rw [div_div_eq_mul_div, div_eq_iff hq_pos.ne']
          calc A * 2 = 2 * A := by ring
            _ = 2 * (A ^ ((3 : ℝ) / 4) * A ^ ((1 : ℝ) / 4)) := by rw [hsp]
            _ = 2 * A ^ ((3 : ℝ) / 4) * A ^ ((1 : ℝ) / 4) := by ring
      _ ≤ 2 * x ^ ((3 : ℝ) / 4) := mul_le_mul_of_nonneg_left hMD34 (by norm_num)
  -- Per-layer bound
  have hlayer : ∀ k ∈ Finset.range (twoAdicCutoffK x + 1),
      |∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
        ((fiOddInnerSumK k δ_ang D₀ D₁ α w - fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ α w) -
         (fiSmoothInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ α w))| ≤
      (1 / 32) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21) := by
    intro k hk
    have hk_le : k ≤ twoAdicCutoffK x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h2k_le : (2 ^ k : ℝ) ≤ 2 * (Real.log x) ^ 24 := two_pow_k_le_log_24 hx_ee hk_le
    -- Part A: Odd sum difference
    have hOdd_bd : ∑ w ∈ gBoxPrimary M₀ M₁,
        |fiOddInnerSumK k δ_ang D₀ D₁ α w - fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ α w| ≤
        (1 / 64) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21) := by
      have hpt : ∀ w ∈ gBoxPrimary M₀ M₁,
          |fiOddInnerSumK k δ_ang D₀ D₁ α w - fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ α w| ≤
          ∑ z ∈ gBoxAll D₀ D₁, ∑ p ∈ PBig,
            if IsFIPairKClean 0 k δ_ang w z ∧ (p : ℤ) ∣ z.norm ∧ (p : ℤ) ∣ (w * z).im then (1 : ℝ) else 0 := by
        intro w hw
        rcases mem_gBoxPrimary_iff.mp hw with ⟨_, hw_prim, hw_odd, _, _⟩
        unfold fiOddInnerSumK fiOddInnerSumKClean
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun z hz => ?_))
        rcases mem_gBoxAll_iff.mp hz with ⟨hz_prim, hz_odd, hz_lo, hz_hi⟩
        have hiff := isFIPairK_iff_clean_and_no_large_prime (P₀ := P₀) (k := k) (δ_ang := δ_ang)
          hw_prim hw_odd hz_prim hz_odd
        by_cases hcl : IsFIPairKClean P₀ k δ_ang w z
        · by_cases hno : ∀ p : ℕ, p.Prime → P₀ < p → ¬ ((p : ℤ) ∣ z.norm ∧ (p : ℤ) ∣ (w * z).im)
          · have hfi : IsFIPairK k δ_ang w z := hiff.mpr ⟨hcl, hno⟩
            rw [if_pos hfi, if_pos hcl, sub_self, abs_zero]
            exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
          · have hnfi : ¬ IsFIPairK k δ_ang w z := fun h => hno (hiff.mp h).2
            rw [if_neg hnfi, if_pos hcl, zero_sub, abs_neg]
            push_neg at hno
            obtain ⟨p, hp, hpgt, hdn, hdim⟩ := hno
            have hp_le_D1 : p ≤ D₁ := by
              have hzn_pos : 0 < z.norm := lt_of_lt_of_le (by exact_mod_cast hD₀_ge1) hz_lo
              have hleZ : (p : ℤ) ≤ z.norm := Int.le_of_dvd hzn_pos hdn
              exact_mod_cast hleZ.trans hz_hi
            have hp_mem : p ∈ PBig := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp_le_D1⟩, hp⟩
            have hcl0 : IsFIPairKClean 0 k δ_ang w z :=
              ⟨hcl.1, hcl.2.1, hcl.2.2.1, fun q hq _ hq0 => absurd (lt_of_lt_of_le hq.pos hq0) (lt_irrefl 0)⟩
            have hge1 : (1 : ℝ) ≤ ∑ q ∈ PBig,
                if IsFIPairKClean 0 k δ_ang w z ∧ (q : ℤ) ∣ z.norm ∧ (q : ℤ) ∣ (w * z).im then (1 : ℝ) else 0 := by
              have hle := Finset.single_le_sum
                (f := fun q : ℕ => if IsFIPairKClean 0 k δ_ang w z ∧ (q : ℤ) ∣ z.norm ∧ (q : ℤ) ∣ (w * z).im then (1 : ℝ) else 0)
                (fun q _ => by split_ifs <;> norm_num) hp_mem
              rwa [if_pos ⟨hcl0, hdn, hdim⟩] at hle
            exact (hα _).trans hge1
        · have hnfi : ¬ IsFIPairK k δ_ang w z := fun h => hcl (hiff.mp h).1
          rw [if_neg hnfi, if_neg hcl, sub_self, abs_zero]
          exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      calc ∑ w ∈ gBoxPrimary M₀ M₁,
              |fiOddInnerSumK k δ_ang D₀ D₁ α w - fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ α w|
          ≤ ∑ w ∈ gBoxPrimary M₀ M₁, ∑ z ∈ gBoxAll D₀ D₁, ∑ p ∈ PBig,
              if IsFIPairKClean 0 k δ_ang w z ∧ (p : ℤ) ∣ z.norm ∧ (p : ℤ) ∣ (w * z).im then (1 : ℝ) else 0 :=
            Finset.sum_le_sum hpt
        _ = ∑ p ∈ PBig,
              ((((gBoxPrimary M₀ M₁) ×ˢ (gBoxAll D₀ D₁)).filter
                (fun wz => IsFIPairKClean 0 k δ_ang wz.1 wz.2 ∧
                  (p : ℤ) ∣ wz.2.norm ∧ (p : ℤ) ∣ (wz.1 * wz.2).im)).card : ℝ) := by
            rw [← Finset.sum_product', Finset.sum_comm]
            refine Finset.sum_congr rfl (fun p _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ p ∈ PBig, (360 * ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((3 : ℝ) / 4) *
              Real.sqrt ((D₁ : ℝ) / (D₀ : ℝ)) / ((p : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum (fun p hp => ?_)
            have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
            have hp_lo : P₀ + 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
            have hp_hi : p ≤ D₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
            exact card_common_prime_pairs_odd_le hp_pr (by omega) hD₀_ge1 hD₀₁ hD₀_le_M₁
              (hp_hi.trans hD₁_le_M₁) hp_hi
        _ = (360 * ((M₁ : ℝ) * (D₁ : ℝ)) ^ ((3 : ℝ) / 4) * Real.sqrt ((D₁ : ℝ) / (D₀ : ℝ))) *
              ∑ p ∈ PBig, (1 : ℝ) / ((p : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun p _ => by ring)
        _ ≤ (360 * x ^ ((3 : ℝ) / 4) * 2) * (2 / L100) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hMD34 (by norm_num)) hD1_div_D0
              (Real.sqrt_nonneg _) (by positivity)) hinv_sq (Finset.sum_nonneg (fun _ _ => by positivity))
              (by positivity)
        _ ≤ (1 / 64) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21) := by
            have hL100_eq : L100 = (Real.log x) ^ 39 * (Real.log x) ^ 40 * (Real.log x) ^ 21 := by
              dsimp only [L100]; ring
            have hL : (64 * 1440 : ℝ) ≤ (Real.log x) ^ 39 * (Real.log x) ^ 40 := by
              have h1 : (1000 : ℝ) ^ 2 ≤ (Real.log x) ^ 2 := pow_le_pow_left₀ (by norm_num) hlog_ge 2
              have h2 : (Real.log x) ^ 2 ≤ (Real.log x) ^ 39 := pow_le_pow_right₀ (by linarith) (by norm_num)
              have h3 : (1 : ℝ) ≤ (Real.log x) ^ 40 := one_le_pow₀ (by linarith)
              nlinarith
            have hdiv : 1440 / L100 ≤ (1 / 64) / (Real.log x) ^ 21 := by
              rw [div_le_div_iff₀ hL100_pos (by positivity)]
              calc 1440 * (Real.log x) ^ 21 = (1 / 64) * ((64 * 1440) * (Real.log x) ^ 21) := by ring
                _ ≤ (1 / 64) * (((Real.log x) ^ 39 * (Real.log x) ^ 40) * (Real.log x) ^ 21) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL (by positivity)) (by norm_num)
                _ = 1 / 64 * L100 := by rw [hL100_eq]
            calc (360 * x ^ ((3 : ℝ) / 4) * 2) * (2 / L100)
                = (1440 / L100) * x ^ ((3 : ℝ) / 4) := by ring
              _ ≤ ((1 / 64) / (Real.log x) ^ 21) * x ^ ((3 : ℝ) / 4) :=
                  mul_le_mul_of_nonneg_right hdiv (by positivity)
              _ = (1 / 64) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21) := by ring
    -- Part B: Smooth sum difference
    have hSmooth_bd : ∑ w ∈ gBoxPrimary M₀ M₁,
        |fiSmoothInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ α w| ≤
        (1 / 64) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21) := by
      have hterm_le : ∀ w ∈ gBoxPrimary M₀ M₁, ∀ z ∈ gBoxAll D₀ D₁, IsCompPairKClean P₀ k δ_ang w z →
          (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z).im : ℝ) ≤
            4 * (Real.log x) ^ 46 / ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := by
        intro w hw z hz hcl
        have hw_lo : (M₀ : ℝ) ≤ (w.norm : ℝ) := by exact_mod_cast (mem_gBoxPrimary_iff.mp hw).2.2.2.1
        have hz_lo : (D₀ : ℝ) ≤ (z.norm : ℝ) := by exact_mod_cast (mem_gBoxAll_iff.mp hz).2.2.1
        have hnorm_ge : (M₀ : ℝ) * (D₀ : ℝ) ≤ ((w * z).norm : ℝ) := by
          rw [Zsqrtd.norm_mul]; push_cast
          exact mul_le_mul hw_lo hz_lo (Nat.cast_nonneg D₀) (by exact_mod_cast gnorm_nonneg w)
        have him_ge : δ_ang * Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ)) ≤ ((w * z).im : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm_ge) (by positivity)) hcl.2.2.1
        have hsq_ge : (1 / (Real.log x) ^ 22) * ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) ≤
            Real.sqrt ((w * z).im : ℝ) := by
          have h1 := Real.sqrt_le_sqrt him_ge
          rw [Real.sqrt_mul (by positivity)] at h1
          have hsqd : Real.sqrt δ_ang = 1 / (Real.log x) ^ 22 := by
            dsimp only [δ_ang]
            rw [Real.sqrt_div (by norm_num), Real.sqrt_one,
                show (Real.log x) ^ 44 = ((Real.log x) ^ 22) ^ 2 by ring, Real.sqrt_sq (by positivity)]
          have hsq4 : Real.sqrt (Real.sqrt ((M₀ : ℝ) * (D₀ : ℝ))) = ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
            congr 1; norm_num
          rwa [hsqd, hsq4] at h1
        have hpos_lo : 0 < (1 / (Real.log x) ^ 22) * ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := by
          have hM0p : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
          have hD0p : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀_ge1
          positivity
        calc (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z).im : ℝ)
            ≤ (2 * (2 * (Real.log x) ^ 24)) /
                ((1 / (Real.log x) ^ 22) * ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2k_le (by norm_num)) hpos_lo hsq_ge
          _ = 4 * (Real.log x) ^ 46 / ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4) := by
              field_simp [hlog_pos.ne']; ring
      set W_wt : ℝ := 4 * (Real.log x) ^ 46 / ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)
      have hW_nn : 0 ≤ W_wt := by positivity
      have hpt : ∀ w ∈ gBoxPrimary M₀ M₁,
          |fiSmoothInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ α w| ≤
          W_wt * ∑ z ∈ gBoxAll D₀ D₁, ∑ p ∈ PBig,
            if (p : ℤ) ∣ z.norm ∧ (p : ℤ) ∣ (w * z).im then (1 : ℝ) else 0 := by
        intro w hw
        rcases mem_gBoxPrimary_iff.mp hw with ⟨_, hw_prim, hw_odd, _, _⟩
        unfold fiSmoothInnerSumK fiSmoothInnerSumKClean
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun z hz => ?_))
        rcases mem_gBoxAll_iff.mp hz with ⟨hz_prim, hz_odd, hz_lo, hz_hi⟩
        have hiff := isCompPairK_iff_clean_and_no_large_prime (P₀ := P₀) (k := k) (δ_ang := δ_ang)
          hw_prim hw_odd hz_prim hz_odd
        by_cases hcl : IsCompPairKClean P₀ k δ_ang w z
        · by_cases hno : ∀ p : ℕ, p.Prime → P₀ < p → ¬ ((p : ℤ) ∣ z.norm ∧ (p : ℤ) ∣ (w * z).im)
          · have hcp : IsCompPairK k δ_ang w z := hiff.mpr ⟨hcl, hno⟩
            rw [if_pos hcp, if_pos hcl, sub_self, abs_zero]
            exact mul_nonneg hW_nn (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
          · have hncp : ¬ IsCompPairK k δ_ang w z := fun h => hno (hiff.mp h).2
            rw [if_neg hncp, if_pos hcl, zero_sub, abs_neg]
            push_neg at hno
            obtain ⟨p, hp, hpgt, hdn, hdim⟩ := hno
            have hp_le_D1 : p ≤ D₁ := by
              have hzn_pos : 0 < z.norm := lt_of_lt_of_le (by exact_mod_cast hD₀_ge1) hz_lo
              exact_mod_cast (Int.le_of_dvd hzn_pos hdn).trans hz_hi
            have hp_mem : p ∈ PBig := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp_le_D1⟩, hp⟩
            have hge1 : (1 : ℝ) ≤ ∑ q ∈ PBig, if (q : ℤ) ∣ z.norm ∧ (q : ℤ) ∣ (w * z).im then (1 : ℝ) else 0 := by
              have hle := Finset.single_le_sum
                (f := fun q : ℕ => if (q : ℤ) ∣ z.norm ∧ (q : ℤ) ∣ (w * z).im then (1 : ℝ) else 0)
                (fun q _ => by split_ifs <;> norm_num) hp_mem
              rwa [if_pos ⟨hdn, hdim⟩] at hle
            have habs_le : |α z.norm.toNat * (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z).im : ℝ)| ≤ W_wt := by
              rw [mul_div_assoc, abs_mul, abs_of_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _))]
              have hnn_div : 0 ≤ (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z).im : ℝ) :=
                div_nonneg (by positivity) (Real.sqrt_nonneg _)
              exact (mul_le_mul_of_nonneg_right (hα _) hnn_div).trans
                (by rw [one_mul]; exact hterm_le w hw z hz hcl)
            exact habs_le.trans (by simpa using mul_le_mul_of_nonneg_left hge1 hW_nn)
        · have hncp : ¬ IsCompPairK k δ_ang w z := fun h => hcl (hiff.mp h).1
          rw [if_neg hncp, if_neg hcl, sub_self, abs_zero]
          exact mul_nonneg hW_nn (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
      calc ∑ w ∈ gBoxPrimary M₀ M₁,
              |fiSmoothInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ α w|
          ≤ ∑ w ∈ gBoxPrimary M₀ M₁, W_wt * ∑ z ∈ gBoxAll D₀ D₁, ∑ p ∈ PBig,
              if (p : ℤ) ∣ z.norm ∧ (p : ℤ) ∣ (w * z).im then (1 : ℝ) else 0 := Finset.sum_le_sum hpt
        _ = W_wt * ∑ p ∈ PBig,
              ((((gBoxPrimary M₀ M₁) ×ˢ (gBoxAll D₀ D₁)).filter
                (fun wz => (p : ℤ) ∣ wz.2.norm ∧ (p : ℤ) ∣ (wz.1 * wz.2).im)).card : ℝ) := by
            rw [← Finset.mul_sum, ← Finset.sum_product', Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl (fun p _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ W_wt * ∑ p ∈ PBig, (162 * (M₁ : ℝ) * (D₁ : ℝ) / ((p : ℝ) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p hp => ?_)) hW_nn
            have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
            have hp_hi : p ≤ D₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
            exact card_common_prime_pairs_smooth_le hp_pr (hp_hi.trans hD₁_le_M₁) hp_hi
        _ = (648 * (Real.log x) ^ 46) * ((M₁ : ℝ) * (D₁ : ℝ) / ((M₀ : ℝ) * (D₀ : ℝ)) ^ ((1 : ℝ) / 4)) *
              ∑ p ∈ PBig, (1 : ℝ) / ((p : ℝ) ^ 2) := by
            dsimp only [W_wt]
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun p _ => by ring)
        _ ≤ (648 * (Real.log x) ^ 46) * (2 * x ^ ((3 : ℝ) / 4)) * (2 / L100) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hMD_ratio (by positivity)) hinv_sq
              (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
        _ ≤ (1 / 64) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21) := by
            have hL100_eq : L100 = (Real.log x) ^ 33 * ((Real.log x) ^ 46 * (Real.log x) ^ 21) := by
              dsimp only [L100]; ring
            have hL : (64 * 2592 : ℝ) ≤ (Real.log x) ^ 33 := by
              have h1 : (1000 : ℝ) ^ 2 ≤ (Real.log x) ^ 2 := pow_le_pow_left₀ (by norm_num) hlog_ge 2
              have h2 : (Real.log x) ^ 2 ≤ (Real.log x) ^ 33 := pow_le_pow_right₀ (by linarith) (by norm_num)
              linarith
            have hdiv : 2592 * (Real.log x) ^ 46 / L100 ≤ (1 / 64) / (Real.log x) ^ 21 := by
              rw [div_le_div_iff₀ hL100_pos (by positivity)]
              calc 2592 * (Real.log x) ^ 46 * (Real.log x) ^ 21
                  = (1 / 64) * ((64 * 2592) * ((Real.log x) ^ 46 * (Real.log x) ^ 21)) := by ring
                _ ≤ (1 / 64) * ((Real.log x) ^ 33 * ((Real.log x) ^ 46 * (Real.log x) ^ 21)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL (by positivity)) (by norm_num)
                _ = 1 / 64 * L100 := by rw [hL100_eq]
            calc (648 * (Real.log x) ^ 46) * (2 * x ^ ((3 : ℝ) / 4)) * (2 / L100)
                = (2592 * (Real.log x) ^ 46 / L100) * x ^ ((3 : ℝ) / 4) := by ring
              _ ≤ ((1 / 64) / (Real.log x) ^ 21) * x ^ ((3 : ℝ) / 4) :=
                  mul_le_mul_of_nonneg_right hdiv (by positivity)
              _ = (1 / 64) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21) := by ring
    calc |∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
            ((fiOddInnerSumK k δ_ang D₀ D₁ α w - fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ α w) -
             (fiSmoothInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ α w))|
        ≤ ∑ w ∈ gBoxPrimary M₀ M₁,
            |β w.norm.toNat *
              ((fiOddInnerSumK k δ_ang D₀ D₁ α w - fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ α w) -
               (fiSmoothInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ α w))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w ∈ gBoxPrimary M₀ M₁,
            (|fiOddInnerSumK k δ_ang D₀ D₁ α w - fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ α w| +
             |fiSmoothInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ α w|) := by
          refine Finset.sum_le_sum (fun w _ => ?_)
          rw [abs_mul]
          calc |β w.norm.toNat| * |_ - _|
              ≤ 1 * |_ - _| := mul_le_mul_of_nonneg_right (hβ _) (abs_nonneg _)
            _ = |_ - _| := one_mul _
            _ ≤ |_| + |_| := abs_sub _ _
      _ = (∑ w ∈ gBoxPrimary M₀ M₁, |fiOddInnerSumK k δ_ang D₀ D₁ α w - fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ α w|) +
          (∑ w ∈ gBoxPrimary M₀ M₁, |fiSmoothInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ α w|) :=
          Finset.sum_add_distrib
      _ ≤ (1 / 32) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21) := by linarith
  have hK_le : ((twoAdicCutoffK x + 1 : ℕ) : ℝ) ≤ Real.log x := twoAdicCutoffK_succ_le_log hx_e1000
  calc |∑ k ∈ Finset.range (twoAdicCutoffK x + 1), _|
      ≤ ∑ k ∈ Finset.range (twoAdicCutoffK x + 1), |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (twoAdicCutoffK x + 1), ((1 / 32) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21)) :=
        Finset.sum_le_sum hlayer
    _ = ((twoAdicCutoffK x + 1 : ℕ) : ℝ) * ((1 / 32) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ Real.log x * ((1 / 32) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21)) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ = (1 / 32) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) := by
        field_simp [hlog_pos.ne']

/-- **Master Clean Pre-Cauchy-Schwarz Dispersion Reduction (FI 1998)**:
Reduces `|∑ d ∑ m α(d) β(m) (fiOddRep (d*m) - fiCompWeight (d*m))|` to `x^(3/4) / (log x)^20`,
provided that for every 2-adic layer `k ≤ twoAdicCutoffK x`, the radially- and Bonferroni-weighted
clean dispersion sum on `gDiskPrimary (M₀ / 2) (2 * M₁)` with `Int.gcd w.re w.im ≤ gCut M₀ D₁`
satisfies `≤ (D₁ * √x) / (576 * (log x)^42)`. -/
theorem bilinear_diff_clean_dispersion_reduction :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∃ X_clean : ℝ, 16 ≤ X_clean ∧
        ∀ x : ℝ, X_clean ≤ x →
          ∀ (D₀ D₁ M₀ M₁ : ℕ) (α β : ℕ → ℝ),
            ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
            D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
            1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
            D₁ * M₁ ≤ ⌊x⌋₊ →
            x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
            PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
            (∀ m, |β m| ≤ 1) →
            (∀ k ≤ twoAdicCutoffK x,
              ∑ w ∈ (gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => Int.gcd w.re w.im ≤ gCut M₀ D₁),
                radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * bonfWeight (P0Clean x) (rBonf x) w *
                  (fiOddInnerSumKClean (P0Clean x) k (1 / (Real.log x) ^ 44) D₀ D₁ (αClean (rBonf x) α) w -
                   fiSmoothInnerSumKClean (P0Clean x) k (1 / (Real.log x) ^ 44) D₀ D₁ (αClean (rBonf x) α) w) ^ 2 ≤
                (D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) →
            |∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁,
                α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m))| ≤
              x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20 := by
  intro δ hδ_pos hδ_le
  obtain ⟨X_tail, hXt16, htail_bd⟩ := tail_fiOddInnerSum_bound_FI δ hδ_pos hδ_le
  obtain ⟨X_2a, hX2a16, h2a_bd⟩ := twoAdic_smooth_comparison_bound_FI δ hδ_pos hδ_le
  obtain ⟨X_ang, hXang16, hang_bd⟩ := angular_comparison_bound_FI δ hδ_pos hδ_le
  obtain ⟨X_om, hXom16, hom_bd⟩ := l1_omega_tail_bound δ hδ_pos hδ_le
  obtain ⟨X_pr, hXpr16, hpr_bd⟩ := l1_large_prime_tail_bound δ hδ_pos hδ_le
  obtain ⟨X_dom, hXdom16, hdom⟩ := exists_log_pow_le_rpow 4 (by norm_num) 8 (2 * δ) (by linarith)
  refine ⟨max (max (max X_tail X_2a) (max X_ang X_om)) (max (max X_pr X_dom) (Real.exp 1000)),
    le_trans hXt16 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro x hx D₀ D₁ M₀ M₁ α β hD₀_fl hD₀₁ hD₁_2 hD₁_hi hM₀ hM₀₁ hM₁_2 hDM hDM_lo hα hβ hdisp
  have hx_tail : X_tail ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx_2a : X_2a ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx_ang : X_ang ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hx_om : X_om ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hx_pr : X_pr ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hx_dom : X_dom ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hx_e1000 : Real.exp 1000 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1000) hx_e1000
  have hlog_ge : 1000 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx_e1000; rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log x := by linarith
  have hDM_hi_R : (D₁ : ℝ) * (M₁ : ℝ) ≤ x := by
    have h1 : (D₁ : ℝ) * (M₁ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hDM
    have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
    linarith
  have hD₀_ge2 : 2 ≤ D₀ := by
    have hx_ge16 : (16 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
      have h16_4 : (16 : ℝ) ^ (4 : ℝ) ≤ Real.exp 1000 := by
        have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h20 : (2.7 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) h2 20
        rw [← Real.exp_nat_mul] at h20
        have hle : Real.exp 20 ≤ Real.exp 1000 := Real.exp_le_exp.mpr (by norm_num)
        norm_num at h20 ⊢; linarith
      have h1 := Real.rpow_le_rpow (by positivity) (h16_4.trans hx_e1000) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)] at h1
      norm_num at h1; exact h1
    have hpow : x ^ ((1 : ℝ) / 4) ≤ x ^ ((1 : ℝ) / 4 + δ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact le_trans (Nat.le_floor (by linarith)) hD₀_fl
  have hM₁_ge1 : 1 ≤ M₁ := le_trans hM₀ hM₀₁
  have hD₁_ge1 : 1 ≤ D₁ := by omega
  -- Check `1 ≤ gCut M₀ D₁` (since `D₁ ≤ M₀`)!
  have hD₁_le_M₀ : D₁ ≤ M₀ := by
    have hD1_r : (D₁ : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ) :=
      (by exact_mod_cast hD₁_hi : (D₁ : ℝ) ≤ (⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hD1_sq : (D₁ : ℝ) ^ 2 ≤ x ^ (1 - 2 * δ) := by
      calc (D₁ : ℝ) ^ 2 ≤ (x ^ ((1 : ℝ) / 2 - δ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD1_r 2
        _ = x ^ (1 - 2 * δ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; push_cast; ring
    have hlog4 := hdom x hx_dom
    have hmul_x : x ^ (1 - 2 * δ) * x ^ (2 * δ) = x := by rw [← Real.rpow_add hx_pos]; simp
    have hstep1 : (D₁ : ℝ) ^ 2 * (4 * (Real.log x) ^ 8) ≤ x := by
      calc (D₁ : ℝ) ^ 2 * (4 * (Real.log x) ^ 8)
          ≤ x ^ (1 - 2 * δ) * x ^ (2 * δ) := mul_le_mul hD1_sq hlog4 (by positivity) (by positivity)
        _ = x := hmul_x
    have hstep2 : x ≤ 2 * (Real.log x) ^ 8 * ((D₀ : ℝ) * (M₀ : ℝ)) := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at hDM_lo
    have hstep3 : (D₀ : ℝ) * (M₀ : ℝ) ≤ (D₁ : ℝ) * (M₀ : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hD₀₁) (Nat.cast_nonneg M₀)
    have hprod : (D₁ : ℝ) * (D₁ : ℝ) ≤ (D₁ : ℝ) * (M₀ : ℝ) := by
      have hpos8 : 0 < (Real.log x) ^ 8 := pow_pos hlog_pos 8
      nlinarith [sq_nonneg (D₁ : ℝ)]
    exact_mod_cast le_of_mul_le_mul_left hprod (by exact_mod_cast hD₁_ge1)
  have hgCut_ge1 : 1 ≤ gCut M₀ D₁ := by
    unfold gCut
    apply Nat.le_floor
    rw [Nat.cast_one, Real.one_le_sqrt, one_le_div (by exact_mod_cast hD₁_ge1)]
    exact_mod_cast hD₁_le_M₀
  -- Lift bilinear difference to Gaussian primary sum
  have hbilin_eq :
      (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁,
          α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m))) =
      ∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
        (fiOddInnerSum D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w) := by
    have hsub : (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁,
          α d * β m * ((fiOddRep (d * m) : ℝ) - fiCompWeight (d * m))) =
        (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁, α d * β m * (fiOddRep (d * m) : ℝ)) -
        (∑ d ∈ Finset.Icc D₀ D₁, ∑ m ∈ Finset.Icc M₀ M₁, α d * β m * fiCompWeight (d * m)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsub, bilinear_fiOddRep_eq_gaussian_sum (by omega) hM₀ α β,
      bilinear_fiCompWeight_eq_gaussian_sum hD₀_ge2 hM₀ α β, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  set δ_ang : ℝ := 1 / (Real.log x) ^ 44
  set K₂ : ℕ := twoAdicCutoffK x
  set P₀ : ℕ := P0Clean x
  set r : ℕ := rBonf x
  set αc : ℕ → ℝ := αClean r α
  -- 6-way telescoping split
  have hT1 := htail_bd x hx_tail D₀ D₁ M₀ M₁ α β hD₀_fl hD₀₁ hD₁_2 hD₁_hi hM₀ hM₀₁ hM₁_2 hDM hα hβ
  have hT2 := h2a_bd x hx_2a D₀ D₁ M₀ M₁ α β hD₀_fl hD₀₁ hD₁_2 hD₁_hi hM₀ hM₀₁ hM₁_2 hDM hDM_lo hα hβ
  have hT3 := hang_bd x hx_ang D₀ D₁ M₀ M₁ α β hD₀_fl hD₀₁ hD₁_2 hD₁_hi hM₀ hM₀₁ hM₁_2 hDM hDM_lo hα hβ
  have hT4 := hom_bd x hx_om D₀ D₁ M₀ M₁ α β hD₀_fl hD₀₁ hD₁_2 hD₁_hi hM₀ hM₀₁ hM₁_2 hDM hDM_lo hα.bound hβ
  have hT5 := hpr_bd x hx_pr D₀ D₁ M₀ M₁ αc β hD₀_fl hD₀₁ hD₁_2 hD₁_hi hM₀ hM₀₁ hM₁_2 hDM hDM_lo
    (αClean_bound r hα.bound) hβ
  -- Term 6: Cauchy-Schwarz in `w ∈ gBoxPrimary M₀ M₁` + positivity majorization!
  have hT6 : |∑ k ∈ Finset.range (K₂ + 1),
        ∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
          (fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ αc w - fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ αc w)| ≤
      (1 / 8) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) := by
    have hper_k : ∀ k ∈ Finset.range (K₂ + 1),
        |∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
          (fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ αc w - fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ αc w)| ≤
        (1 / 8) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21) := by
      intro k hk
      have hk_le : k ≤ K₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc |∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
            (fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ αc w - fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ αc w)|
          ≤ Real.sqrt (9 * (M₁ : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42))) := by
            refine Real.le_sqrt_of_sq_le ?_
            rw [sq_abs]
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (gBoxPrimary M₀ M₁)
              (fun w => β w.norm.toNat)
              (fun w => fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ αc w - fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ αc w)
            have hβ2 : ∑ w ∈ gBoxPrimary M₀ M₁, (β w.norm.toNat) ^ 2 ≤ 9 * (M₁ : ℝ) := by
              calc ∑ w ∈ gBoxPrimary M₀ M₁, (β w.norm.toNat) ^ 2
                  ≤ ∑ _w ∈ gBoxPrimary M₀ M₁, (1 : ℝ) := by
                    refine Finset.sum_le_sum (fun w _ => ?_)
                    rw [← sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg _) (hβ _) 2
                _ = ((gBoxPrimary M₀ M₁).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                _ ≤ 9 * (M₁ : ℝ) := by exact_mod_cast card_gBoxPrimary_le hM₁_ge1
            have hsub : gBoxPrimary M₀ M₁ ⊆
                (gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => Int.gcd w.re w.im ≤ gCut M₀ D₁) := by
              intro w hw
              refine Finset.mem_filter.mpr ⟨gBoxPrimary_subset_gDiskPrimary hw, ?_⟩
              have hprim : IsPrimitive w := (mem_gBoxPrimary_iff.mp hw).2.1
              rw [hprim]; exact hgCut_ge1
            have hmaj : ∑ w ∈ gBoxPrimary M₀ M₁,
                  (fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ αc w - fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ αc w) ^ 2 ≤
                ∑ w ∈ (gDiskPrimary (M₀ / 2) (2 * M₁)).filter (fun w => Int.gcd w.re w.im ≤ gCut M₀ D₁),
                  radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * bonfWeight P₀ r w *
                    (fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ αc w - fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ αc w) ^ 2 := by
              calc ∑ w ∈ gBoxPrimary M₀ M₁, _ ^ 2
                  = ∑ w ∈ gBoxPrimary M₀ M₁,
                      radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) * bonfWeight P₀ r w * _ ^ 2 := by
                    refine Finset.sum_congr rfl (fun w hw => ?_)
                    rcases mem_gBoxPrimary_iff.mp hw with ⟨_, hw_prim, _, hw_lo, hw_hi⟩
                    rw [radBump_eq_one_of_mem (by exact_mod_cast hM₀) (by exact_mod_cast hw_lo) (by exact_mod_cast hw_hi),
                        bonfWeight_eq_one_of_prim P₀ r hw_prim, mul_one, one_mul]
                _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ =>
                    mul_nonneg (mul_nonneg (radBump_nonneg _ _ _) (bonfWeight_nonneg (rBonf_even x) w)) (sq_nonneg _))
            exact hcs.trans (mul_le_mul hβ2 (hmaj.trans (hdisp k hk_le))
              (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
        _ ≤ (1 / 8) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21) := by
            rw [Real.sqrt_le_left (by positivity)]
            have hprod_le : 9 * (M₁ : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) ≤
                x ^ ((3 : ℝ) / 2) / (64 * (Real.log x) ^ 42) := by
              have hx32 : x * Real.sqrt x = x ^ ((3 : ℝ) / 2) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx_pos.le (by norm_num)]
                congr 1; norm_num
              calc 9 * (M₁ : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42))
                  = ((D₁ : ℝ) * (M₁ : ℝ)) * Real.sqrt x / (64 * (Real.log x) ^ 42) := by ring
                _ ≤ x * Real.sqrt x / (64 * (Real.log x) ^ 42) :=
                    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDM_hi_R (Real.sqrt_nonneg x)) (by positivity)
                _ = x ^ ((3 : ℝ) / 2) / (64 * (Real.log x) ^ 42) := by rw [hx32]
            have hsq_rhs : ((1 / 8) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21)) ^ 2 =
                x ^ ((3 : ℝ) / 2) / (64 * (Real.log x) ^ 42) := by
              have hx32 : (x ^ ((3 : ℝ) / 4)) ^ 2 = x ^ ((3 : ℝ) / 2) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; norm_num
              calc ((1 / 8) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21)) ^ 2
                  = (x ^ ((3 : ℝ) / 4)) ^ 2 / (64 * (Real.log x) ^ 42) := by ring
                _ = x ^ ((3 : ℝ) / 2) / (64 * (Real.log x) ^ 42) := by rw [hx32]
            rw [hsq_rhs]; exact hprod_le
    have hK_le : ((K₂ + 1 : ℕ) : ℝ) ≤ Real.log x := twoAdicCutoffK_succ_le_log hx_e1000
    calc |∑ k ∈ Finset.range (K₂ + 1), _|
        ≤ ∑ k ∈ Finset.range (K₂ + 1), |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (K₂ + 1), ((1 / 8) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21)) :=
          Finset.sum_le_sum hper_k
      _ = ((K₂ + 1 : ℕ) : ℝ) * ((1 / 8) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ Real.log x * ((1 / 8) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 21)) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = (1 / 8) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) := by field_simp [hlog_pos.ne']
  -- Combine all 6 pieces: `1/8 + 1/8 + 1/2 + 1/32 + 1/32 + 1/8 = 15/16 ≤ 1`!
  set S1 := ∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
      (fiOddInnerSum D₀ D₁ α w - ∑ k ∈ Finset.range (K₂ + 1), fiOddInnerSumK k δ_ang D₀ D₁ α w)
  set S2 := ∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
      ((∑ k ∈ Finset.range (K₂ + 1), fiSmoothInnerSumK k δ_ang D₀ D₁ α w) -
       fiLocalSmoothInnerSum δ_ang D₀ D₁ α w)
  set S3 := ∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
      (fiLocalSmoothInnerSum δ_ang D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w)
  set S4 := ∑ k ∈ Finset.range (K₂ + 1), ∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
      ((fiOddInnerSumK k δ_ang D₀ D₁ α w - fiOddInnerSumK k δ_ang D₀ D₁ αc w) -
       (fiSmoothInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ αc w))
  set S5 := ∑ k ∈ Finset.range (K₂ + 1), ∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
      ((fiOddInnerSumK k δ_ang D₀ D₁ αc w - fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ αc w) -
       (fiSmoothInnerSumK k δ_ang D₀ D₁ αc w - fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ αc w))
  set S6 := ∑ k ∈ Finset.range (K₂ + 1), ∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
      (fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ αc w - fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ αc w)
  have htele : (∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
        (fiOddInnerSum D₀ D₁ α w - fiSmoothInnerSum D₀ D₁ α w)) =
      S1 + S2 + S3 + S4 + S5 + S6 := by
    dsimp only [S1, S2, S3, S4, S5, S6]
    rw [Finset.sum_comm (s := Finset.range (K₂ + 1)) (t := gBoxPrimary M₀ M₁),
        Finset.sum_comm (s := Finset.range (K₂ + 1)) (t := gBoxPrimary M₀ M₁),
        Finset.sum_comm (s := Finset.range (K₂ + 1)) (t := gBoxPrimary M₀ M₁)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum_k : (∑ k ∈ Finset.range (K₂ + 1),
          ((fiOddInnerSumK k δ_ang D₀ D₁ α w - fiOddInnerSumK k δ_ang D₀ D₁ αc w) -
           (fiSmoothInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ αc w))) +
        (∑ k ∈ Finset.range (K₂ + 1),
          ((fiOddInnerSumK k δ_ang D₀ D₁ αc w - fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ αc w) -
           (fiSmoothInnerSumK k δ_ang D₀ D₁ αc w - fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ αc w))) +
        (∑ k ∈ Finset.range (K₂ + 1),
          (fiOddInnerSumKClean P₀ k δ_ang D₀ D₁ αc w - fiSmoothInnerSumKClean P₀ k δ_ang D₀ D₁ αc w)) =
        (∑ k ∈ Finset.range (K₂ + 1), fiOddInnerSumK k δ_ang D₀ D₁ α w) -
        (∑ k ∈ Finset.range (K₂ + 1), fiSmoothInnerSumK k δ_ang D₀ D₁ α w) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    linear_combination -β w.norm.toNat * hsum_k
  rw [hbilin_eq, htele]
  have htri1 := abs_add_le (S1 + S2 + S3 + S4 + S5) S6
  have htri2 := abs_add_le (S1 + S2 + S3 + S4) S5
  have htri3 := abs_add_le (S1 + S2 + S3) S4
  have htri4 := abs_add_le (S1 + S2) S3
  have htri5 := abs_add_le S1 S2
  have hnn_tgt : 0 ≤ x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20 := by positivity
  linarith [htri1, htri2, htri3, htri4, htri5, hT1, hT2, hT3, hT4, hT5, hT6]

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
