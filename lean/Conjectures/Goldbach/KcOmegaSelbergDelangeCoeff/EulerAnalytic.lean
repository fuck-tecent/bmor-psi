import Mathlib

/-!
# Analyticity and Uniform Bounds for the Normalized Euler Product `F_b(ξ)`

Proves that for both the general (`flat = false`) and squarefree (`flat = true`) cases:
1. The finite Euler products `Gpart_C flat b ξ y` converge as `y → ∞` to a holomorphic limit
   `G flat b ξ` on the open disc `{ξ | ‖ξ‖ < R_open}` (`R_open = pR` if `flat = false`,
   `R_open = R + 2` if `flat = true`).
2. The normalized function
     `F(ξ) = Complex.exp (ξ * (sb b : ℂ)) * G ξ / Complex.Gamma (1 + ξ)`
   is holomorphic on `Metric.ball 0 R_open` and bounded uniformly in `b` and `‖ξ‖ ≤ R_rad`
   (`R_rad = (R + pR) / 2` if `flat = false`, `R_rad = R + 1` if `flat = true`).
-/

namespace KcOmegaSDCoeff

noncomputable section

open Complex Real Filter Finset Topology

def kc_pR (R : ℝ) : ℕ :=
  sInf {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}

def kc_sb (b : ℤ) : ℝ :=
  ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)

def kc_rad (R : ℝ) (flat : Bool) : ℝ :=
  if flat then R + 1 else (R + (kc_pR R : ℝ)) / 2

def kc_openRad (R : ℝ) (flat : Bool) : ℝ :=
  if flat then R + 2 else (kc_pR R : ℝ)

def kc_PhiC (flat : Bool) (b : ℤ) (ξ : ℂ) (p : ℕ) : ℂ :=
  if 2 < p ∧ ¬ ((p : ℤ) ∣ b) then
    if flat then 1 + ((p : ℂ) - 1) * ξ / (((p : ℂ) - 2) * (p : ℂ))
    else 1 + ((p : ℂ) - 1) * ξ / (((p : ℂ) - 2) * ((p : ℂ) - ξ))
  else if p = 2 then
    if Even b then 1 else if flat then 1 / 2 else 1 / (2 - ξ)
  else 1

def kc_GpartC (flat : Bool) (b : ℤ) (ξ : ℂ) (y : ℕ) : ℂ :=
  ∏ p ∈ (Finset.range y).filter Nat.Prime,
    Complex.exp (ξ * (Real.log (1 - 1 / (p : ℝ)) : ℂ)) * kc_PhiC flat b ξ p

def kc_fac (flat : Bool) (b : ℤ) (ξ : ℂ) (p : ℕ) : ℂ :=
  if Nat.Prime p then
    if 2 < p ∧ (p : ℤ) ∣ b then
      Complex.exp (ξ * ((1 / (p : ℝ) + Real.log (1 - 1 / (p : ℝ)) : ℝ) : ℂ))
    else
      Complex.exp (ξ * (Real.log (1 - 1 / (p : ℝ)) : ℂ)) * kc_PhiC flat b ξ p
  else 1

lemma kc_pR_spec {R : ℝ} : Nat.Prime (kc_pR R) ∧ R < (kc_pR R : ℝ) := by
  have hne : {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}.Nonempty := by
    obtain ⟨N, hN⟩ := exists_nat_gt R
    obtain ⟨p, hpN, hpp⟩ := Nat.exists_infinite_primes (N + 1)
    exact ⟨p, hpp, hN.trans_le (by exact_mod_cast (Nat.le_succ N).trans hpN)⟩
  exact Nat.sInf_mem hne

lemma kc_pR_le_of_prime_gt {R : ℝ} {p : ℕ} (hp : Nat.Prime p) (hR : R < (p : ℝ)) :
    kc_pR R ≤ p :=
  Nat.sInf_le ⟨hp, hR⟩

lemma kc_rad_lt_openRad {R : ℝ} (hR : 0 < R) (flat : Bool) :
    kc_rad R flat < kc_openRad R flat := by
  cases flat with
  | true =>
    simp only [kc_rad, kc_openRad, ite_true]
    linarith
  | false =>
    simp only [kc_rad, kc_openRad, Bool.false_eq_true, ite_false]
    have hlt : R < (kc_pR R : ℝ) := kc_pR_spec.2
    linarith

lemma kc_rad_pos {R : ℝ} (hR : 0 < R) (flat : Bool) : 0 < kc_rad R flat := by
  cases flat with
  | true => simp only [kc_rad, ite_true]; linarith
  | false =>
    simp only [kc_rad, Bool.false_eq_true, ite_false]
    have hlt : R < (kc_pR R : ℝ) := kc_pR_spec.2
    linarith

/-- Elementary bound on `t + log(1 - t)` for `0 ≤ t ≤ 1/2`. -/
lemma abs_add_log_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 1 / 2) :
    |t + Real.log (1 - t)| ≤ 2 * t ^ 2 := by
  have ht1 : |t| < 1 := by rw [abs_of_nonneg ht0]; linarith
  have hlog := Real.abs_log_sub_add_sum_range_le (x := t) ht1 1
  simp only [Finset.sum_range_one, zero_add, Nat.cast_zero, pow_one, div_one,
    abs_of_nonneg ht0] at hlog
  refine hlog.trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1 - t)]
  change t ^ 2 ≤ 2 * t ^ 2 * (1 - t)
  nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 2 * t by linarith)]

/-- Unramified Euler factor error bound for `t = 1/p ≤ 1/4` and `R * t ≤ 1/2`. -/
lemma kc_scaled_factor_bound {R t : ℝ} (ht : 0 ≤ t) (ht4 : t ≤ 1 / 4)
    (hst : R * t ≤ 1 / 2) (z w : ℂ) (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖Complex.exp (z * (Real.log (1 - t) : ℂ)) *
      (1 + (z * (t : ℂ) * (1 - t)) / ((1 - 2 * (t : ℂ)) * (1 - w * t))) - 1‖ ≤
      (4 * R ^ 2 + 2 * R + 4 * R * (1 + 2 * R) + 16 * R ^ 2) * t ^ 2 := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hlog' : |t + Real.log (1 - t)| ≤ 2 * t ^ 2 := abs_add_log_one_sub_le ht (by linarith)
  have hlognorm : |Real.log (1 - t)| ≤ 2 * t := by
    rw [abs_le] at hlog' ⊢
    have htq := mul_nonneg ht (show 0 ≤ 1 - 2 * t by linarith)
    constructor <;> nlinarith [hlog'.1, hlog'.2]
  let u : ℂ := z * (Real.log (1 - t) : ℂ)
  let D : ℂ := (1 - 2 * (t : ℂ)) * (1 - w * t)
  let A : ℂ := (z * (t : ℂ) * (1 - t)) / D
  have hnt : ‖(t : ℂ)‖ = t := by simp [Complex.norm_real, abs_of_nonneg ht, Real.norm_eq_abs]
  have hnu : ‖u‖ ≤ 2 * R * t := by
    dsimp [u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖z‖ * |Real.log (1 - t)| ≤ R * (2 * t) := mul_le_mul hz hlognorm (abs_nonneg _) hR
      _ = 2 * R * t := by ring
  have hun : ‖u‖ ≤ 1 := by linarith
  have hexp := Complex.norm_exp_sub_one_sub_id_le hun
  have hexp1 := Complex.norm_exp_sub_one_le hun
  have hwt : ‖w * (t : ℂ)‖ ≤ R * t := by rw [norm_mul, hnt]; gcongr
  have hD1 : ‖(1 : ℂ) - 2 * (t : ℂ)‖ = 1 - 2 * t := by
    rw [show (1 : ℂ) - 2 * (t : ℂ) = ((1 - 2 * t : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hD2 : 1 / 2 ≤ ‖(1 : ℂ) - w * (t : ℂ)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (w * (t : ℂ))
    rw [norm_one] at h
    linarith
  have hD : 1 / 4 ≤ ‖D‖ := by
    dsimp [D]
    rw [norm_mul, hD1]
    calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ (1 - 2 * t) * ‖(1 : ℂ) - w * (t : ℂ)‖ := mul_le_mul (by linarith) hD2 (by norm_num) (by linarith)
  have hDn : 0 < ‖D‖ := by linarith
  have hDn' : D ≠ 0 := norm_pos_iff.mp hDn
  have h1t : ‖(1 : ℂ) - t‖ ≤ 1 := by
    rw [show (1 : ℂ) - t = ((1 - t : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hA : ‖A‖ ≤ 4 * R * t := by
    dsimp only [A]
    rw [norm_div, norm_mul, norm_mul, hnt, div_le_iff₀ hDn]
    calc ‖z‖ * t * ‖(1 : ℂ) - t‖ ≤ R * t * 1 := by gcongr
      _ ≤ 4 * R * t * ‖D‖ := by nlinarith [mul_nonneg (mul_nonneg hR ht) (show 0 ≤ 4 * ‖D‖ - 1 by linarith)]
  have hbrack : ‖(1 : ℂ) + w - 2 * (t : ℂ) * w‖ ≤ 1 + 2 * R := by
    calc ‖(1 : ℂ) + w - 2 * (t : ℂ) * w‖
        ≤ ‖(1 : ℂ) + w‖ + ‖2 * (t : ℂ) * w‖ := norm_sub_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖w‖) + ‖2 * (t : ℂ) * w‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 1 + 2 * R := by
        rw [norm_one, norm_mul, norm_mul, hnt]
        norm_num
        nlinarith [mul_nonneg (norm_nonneg w) (show 0 ≤ 1 - 2 * t by linarith)]
  have hAd : ‖A - z * t‖ ≤ (4 * R * (1 + 2 * R)) * t ^ 2 := by
    have hid : A - z * t = z * (t : ℂ) ^ 2 * (1 + w - 2 * t * w) / D := by
      dsimp only [A]
      field_simp [hDn']
      dsimp [D]
      ring
    rw [hid, norm_div, norm_mul, norm_mul, norm_pow, hnt, div_le_iff₀ hDn]
    calc ‖z‖ * t ^ 2 * ‖(1 : ℂ) + w - 2 * t * w‖ ≤ R * t ^ 2 * (1 + 2 * R) := by gcongr
      _ ≤ 4 * R * (1 + 2 * R) * t ^ 2 * ‖D‖ := by
        nlinarith [mul_nonneg (show 0 ≤ R * t ^ 2 * (1 + 2 * R) by positivity)
          (show 0 ≤ 4 * ‖D‖ - 1 by linarith)]
  have huadd : ‖u + z * t‖ ≤ R * (2 * t ^ 2) := by
    rw [show u + z * t = z * ((t + Real.log (1 - t) : ℝ) : ℂ) by dsimp [u]; push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hz hlog' (abs_nonneg _) hR
  change ‖Complex.exp u * (1 + A) - 1‖ ≤ _
  have he : Complex.exp u * (1 + A) - 1 =
      (Complex.exp u - 1 - u) + (u + z * t) + (A - z * t) + (Complex.exp u - 1) * A := by ring
  rw [he]
  calc ‖(Complex.exp u - 1 - u) + (u + z * t) + (A - z * t) + (Complex.exp u - 1) * A‖
      ≤ ‖Complex.exp u - 1 - u‖ + ‖u + z * t‖ + ‖A - z * t‖ + ‖(Complex.exp u - 1) * A‖ := by
        apply (norm_add_le _ _).trans; gcongr
        apply (norm_add_le _ _).trans; gcongr
        exact norm_add_le _ _
    _ ≤ (2 * R * t) ^ 2 + R * (2 * t ^ 2) + (4 * R * (1 + 2 * R)) * t ^ 2 + (2 * (2 * R * t)) * (4 * R * t) := by
        rw [norm_mul]
        gcongr
        · exact hexp.trans (by gcongr)
        · exact hexp1.trans (by gcongr)
    _ = (4 * R ^ 2 + 2 * R + 4 * R * (1 + 2 * R) + 16 * R ^ 2) * t ^ 2 := by ring

lemma kc_unram_tail_bound {R : ℝ} (hR : 0 ≤ R) {p : ℕ} (hp4 : 4 < (p : ℝ)) (hpR : 2 * R < (p : ℝ))
    (z w : ℂ) (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖Complex.exp (z * (Real.log (1 - 1 / (p : ℝ)) : ℂ)) *
      (1 + ((p : ℂ) - 1) * z / (((p : ℂ) - 2) * ((p : ℂ) - w))) - 1‖ ≤
      (4 * R ^ 2 + 2 * R + 4 * R * (1 + 2 * R) + 16 * R ^ 2) * (1 / (p : ℝ) ^ 2) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have h := kc_scaled_factor_bound (R := R) (t := 1 / (p : ℝ)) (by positivity)
    ((div_le_iff₀ hp0).2 (by linarith)) (by rw [mul_one_div, div_le_iff₀ hp0]; linarith) z w hz hw
  push_cast at h
  rw [div_pow, one_pow] at h
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hconv (v : ℂ) : 1 - v * (1 / (p : ℂ)) = ((p : ℂ) - v) / p := by field_simp [hpC]
  rw [hconv, hconv, show (1 : ℂ) - 1 / (p : ℂ) = ((p : ℂ) - 1) / p by field_simp [hpC]] at h
  rw [show z * (1 / (p : ℂ)) * (((p : ℂ) - 1) / p) / ((((p : ℂ) - 2) / p) * (((p : ℂ) - w) / p)) =
      ((p : ℂ) - 1) * z / (((p : ℂ) - 2) * ((p : ℂ) - w)) by
    simp only [div_eq_mul_inv, one_mul, mul_inv_rev, inv_inv]
    calc z * (p : ℂ)⁻¹ * (((p : ℂ) - 1) * (p : ℂ)⁻¹) *
          ((p : ℂ) * ((p : ℂ) - w)⁻¹ * ((p : ℂ) * ((p : ℂ) - 2)⁻¹))
        = (((p : ℂ) - 1) * z * (((p : ℂ) - w)⁻¹ * ((p : ℂ) - 2)⁻¹)) *
          (((p : ℂ)⁻¹ * p) * ((p : ℂ)⁻¹ * p)) := by ring
      _ = _ := by simp [hpC]] at h
  exact h

/-- Uniform bound on `‖kc_fac flat b ξ p - 1‖` for large `p`, independent of `b`. -/
lemma kc_fac_tail_bound {R : ℝ} (hR : 0 ≤ R) (flat : Bool) (b : ℤ)
    {p : ℕ} (hp4 : 4 < (p : ℝ)) (hpR : 2 * R < (p : ℝ))
    {ξ : ℂ} (hξ : ‖ξ‖ ≤ R) :
    ‖kc_fac flat b ξ p - 1‖ ≤
      (4 * R ^ 2 + 4 * R + 4 * R * (1 + 2 * R) + 16 * R ^ 2) * (1 / (p : ℝ) ^ 2) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hq : 0 ≤ 1 / (p : ℝ) ^ 2 := by positivity
  by_cases hp : Nat.Prime p
  · have hp2 : 2 < p := by
      have : (2 : ℝ) < (p : ℝ) := by linarith
      exact_mod_cast this
    by_cases hd : (p : ℤ) ∣ b
    · have hcond : 2 < p ∧ (p : ℤ) ∣ b := ⟨hp2, hd⟩
      simp only [kc_fac, if_pos hp, if_pos hcond]
      have hlog : |1 / (p : ℝ) + Real.log (1 - 1 / (p : ℝ))| ≤ 2 * (1 / (p : ℝ)) ^ 2 :=
        abs_add_log_one_sub_le (by positivity) ((div_le_iff₀ hp0).2 (by linarith))
      have harg : ‖ξ * ((1 / (p : ℝ) + Real.log (1 - 1 / (p : ℝ)) : ℝ) : ℂ)‖ ≤
          2 * R * (1 / (p : ℝ) ^ 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖ξ‖ * |1 / (p : ℝ) + Real.log (1 - 1 / (p : ℝ))|
            ≤ R * (2 * (1 / (p : ℝ)) ^ 2) := mul_le_mul hξ hlog (abs_nonneg _) hR
          _ = 2 * R * (1 / (p : ℝ) ^ 2) := by rw [div_pow, one_pow]; ring
      have harg1 : ‖ξ * ((1 / (p : ℝ) + Real.log (1 - 1 / (p : ℝ)) : ℝ) : ℂ)‖ ≤ 1 := by
        refine harg.trans ?_
        have h1 : 2 * R / (p : ℝ) ≤ 1 := (div_le_one hp0).mpr hpR.le
        have h2 : 1 / (p : ℝ) ≤ 1 := (div_le_one hp0).mpr (by linarith)
        calc 2 * R * (1 / (p : ℝ) ^ 2) = (2 * R / (p : ℝ)) * (1 / (p : ℝ)) := by ring
          _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
          _ = 1 := one_mul 1
      have hexp := Complex.norm_exp_sub_one_le harg1
      calc ‖Complex.exp (ξ * ((1 / (p : ℝ) + Real.log (1 - 1 / (p : ℝ)) : ℝ) : ℂ)) - 1‖
          ≤ 2 * ‖ξ * ((1 / (p : ℝ) + Real.log (1 - 1 / (p : ℝ)) : ℝ) : ℂ)‖ := hexp
        _ ≤ 2 * (2 * R * (1 / (p : ℝ) ^ 2)) := by linarith
        _ ≤ (4 * R ^ 2 + 4 * R + 4 * R * (1 + 2 * R) + 16 * R ^ 2) * (1 / (p : ℝ) ^ 2) := by
          have hnonneg : 0 ≤ (4 * R ^ 2 + 4 * R * (1 + 2 * R) + 16 * R ^ 2) * (1 / (p : ℝ) ^ 2) := by
            positivity
          linarith
    · have hcond1 : ¬ (2 < p ∧ (p : ℤ) ∣ b) := fun h => hd h.2
      have hcond2 : 2 < p ∧ ¬ ((p : ℤ) ∣ b) := ⟨hp2, hd⟩
      simp only [kc_fac, kc_PhiC, if_pos hp, if_neg hcond1, if_pos hcond2]
      cases flat with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hu := kc_unram_tail_bound hR hp4 hpR ξ ξ hξ hξ
        refine hu.trans ?_
        have : 0 ≤ 2 * R * (1 / (p : ℝ) ^ 2) := by positivity
        linarith
      | true =>
        simp only [ite_true]
        have hu := kc_unram_tail_bound hR hp4 hpR ξ 0 hξ (by simpa using hR)
        simp only [sub_zero] at hu
        refine hu.trans ?_
        have : 0 ≤ 2 * R * (1 / (p : ℝ) ^ 2) := by positivity
        linarith
  · simp only [kc_fac, if_neg hp, sub_self, norm_zero]
    positivity

/-- Identity relating `exp(ξ * sb b) * GpartC flat b ξ y` to `∏ p < y, kc_fac flat b ξ p`
for all `y > b.natAbs`. -/
lemma exp_sb_mul_GpartC_eq_prod_fac (flat : Bool) {b : ℤ} (hb : b ≠ 0) (ξ : ℂ)
    {y : ℕ} (hy : b.natAbs < y) :
    Complex.exp (ξ * (kc_sb b : ℂ)) * kc_GpartC flat b ξ y =
      ∏ p ∈ Finset.range y, kc_fac flat b ξ p := by
  have hsub : (Int.natAbs b).primeFactors.filter (fun p => 2 < p) ⊆
      (Finset.range y).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_range] at hp ⊢
    refine ⟨(Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hp.1.2.1).trans_lt hy, hp.1.1⟩
  have hsb : Complex.exp (ξ * (kc_sb b : ℂ)) =
      ∏ p ∈ (Finset.range y).filter Nat.Prime,
        Complex.exp (if 2 < p ∧ (p : ℤ) ∣ b then ξ * ((1 / (p : ℝ) : ℝ) : ℂ) else 0) := by
    unfold kc_sb
    push_cast
    rw [Finset.mul_sum, Complex.exp_sum, ← Finset.prod_subset hsub]
    · apply Finset.prod_congr rfl
      intro p hp
      simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
      have hd : (p : ℤ) ∣ b := Int.natCast_dvd.mpr hp.1.2.1
      rw [if_pos ⟨hp.2, hd⟩]
    · intro p hp hnot
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      have hnot' : ¬ (2 < p ∧ (p : ℤ) ∣ b) := by
        intro h
        apply hnot
        simp only [Finset.mem_filter, Nat.mem_primeFactors]
        exact ⟨⟨hp.2, Int.natCast_dvd.mp h.2, Int.natAbs_ne_zero.mpr hb⟩, h.1⟩
      rw [if_neg hnot', Complex.exp_zero]
  rw [hsb, kc_GpartC, ← Finset.prod_mul_distrib]
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p _
  by_cases hp : Nat.Prime p
  · simp only [if_pos hp, kc_fac]
    by_cases hcond : 2 < p ∧ (p : ℤ) ∣ b
    · have hnot2 : p ≠ 2 := by omega
      have hphi : kc_PhiC flat b ξ p = 1 := by
        simp only [kc_PhiC, show ¬ (2 < p ∧ ¬ ((p : ℤ) ∣ b)) from fun h => h.2 hcond.2,
          ite_false, if_neg hnot2]
      rw [if_pos hcond, if_pos hcond, hphi, mul_one, ← Complex.exp_add]
      congr 1; push_cast; ring
    · rw [if_neg hcond, if_neg hcond, Complex.exp_zero, one_mul]
  · simp only [if_neg hp, kc_fac]

/-- Holomorphicity of each `kc_fac` factor on `Metric.ball 0 (kc_openRad R flat)`. -/
lemma kc_fac_differentiableOn {R : ℝ} (hR : 0 < R) (flat : Bool) {b : ℤ}
    (hdiv : flat = false → ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ b) (p : ℕ) :
    DifferentiableOn ℂ (fun ξ => kc_fac flat b ξ p) (Metric.ball 0 (kc_openRad R flat)) := by
  intro ξ hξ
  apply DifferentiableAt.differentiableWithinAt
  have hξ_lt : ‖ξ‖ < kc_openRad R flat := by simpa [Metric.mem_ball, dist_zero_right] using hξ
  by_cases hp : Nat.Prime p
  · by_cases h1 : 2 < p ∧ (p : ℤ) ∣ b
    · simp only [kc_fac, if_pos hp, if_pos h1]
      fun_prop
    · by_cases h2 : 2 < p ∧ ¬ ((p : ℤ) ∣ b)
      · simp only [kc_fac, kc_PhiC, if_pos hp, if_neg h1, if_pos h2]
        have hp2 : (p : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne_of_gt h2.1)
        have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
        cases flat with
        | true =>
          simp only [ite_true]
          have hden : ((p : ℂ) - 2) * (p : ℂ) ≠ 0 := mul_ne_zero hp2 hp0
          fun_prop (disch := assumption)
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have hRltp : R < (p : ℝ) := by
            by_contra hle
            exact h2.2 (hdiv rfl p hp (not_lt.mp hle))
          have hpRle : (kc_pR R : ℝ) ≤ (p : ℝ) := by exact_mod_cast kc_pR_le_of_prime_gt hp hRltp
          have hpx : (p : ℂ) - ξ ≠ 0 := by
            intro heq
            have : ‖ξ‖ = (p : ℝ) := by rw [← sub_eq_zero.mp heq, Complex.norm_natCast]
            simp only [kc_openRad, Bool.false_eq_true, ite_false] at hξ_lt
            linarith
          have hden : ((p : ℂ) - 2) * ((p : ℂ) - ξ) ≠ 0 := mul_ne_zero hp2 hpx
          fun_prop (disch := assumption)
      · by_cases hp2 : p = 2
        · by_cases hev : Even b
          · simp only [kc_fac, kc_PhiC, if_pos hp, if_neg h1, if_neg h2, if_pos hp2, if_pos hev]
            fun_prop
          · simp only [kc_fac, kc_PhiC, if_pos hp, if_neg h1, if_neg h2, if_pos hp2, if_neg hev]
            cases flat with
            | true => simp only [ite_true]; fun_prop
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              have hndiv2 : ¬ ((2 : ℤ) ∣ b) := by simpa [even_iff_two_dvd] using hev
              have hRlt2 : R < (2 : ℝ) := by
                by_contra hle
                exact hndiv2 (hdiv rfl 2 Nat.prime_two (not_lt.mp hle))
              have hpRle2 : (kc_pR R : ℝ) ≤ 2 := by
                exact_mod_cast kc_pR_le_of_prime_gt Nat.prime_two hRlt2
              have h2x : (2 : ℂ) - ξ ≠ 0 := by
                intro heq
                have : ‖ξ‖ = 2 := by rw [← sub_eq_zero.mp heq]; norm_num
                simp only [kc_openRad, Bool.false_eq_true, ite_false] at hξ_lt
                linarith
              fun_prop (disch := assumption)
        · simp only [kc_fac, kc_PhiC, if_pos hp, if_neg h1, if_neg h2, if_neg hp2]
          fun_prop
  · simp only [kc_fac, if_neg hp]
    fun_prop

/-- Uniform bound on `‖kc_fac flat b ξ p‖` for any single `p`, independent of `b`,
for all `‖ξ‖ ≤ kc_rad R flat`. -/
lemma kc_fac_pointwise_bound {R : ℝ} (hR : 0 < R) (flat : Bool) (p : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ b : ℤ,
      (flat = false → ∀ q : ℕ, Nat.Prime q → (q : ℝ) ≤ R → (q : ℤ) ∣ b) →
      ∀ ξ : ℂ, ‖ξ‖ ≤ kc_rad R flat → ‖kc_fac flat b ξ p‖ ≤ M := by
  let Rrad := kc_rad R flat
  have hRrad : 0 < Rrad := kc_rad_pos hR flat
  by_cases hp : Nat.Prime p
  · have hp2_ge : 2 ≤ p := hp.two_le
    have hlog_bd : 0 ≤ |Real.log (1 - 1 / (p : ℝ))| := abs_nonneg _
    have hexp_log : ∀ ξ : ℂ, ‖ξ‖ ≤ Rrad →
        ‖Complex.exp (ξ * (Real.log (1 - 1 / (p : ℝ)) : ℂ))‖ ≤
          Real.exp (Rrad * |Real.log (1 - 1 / (p : ℝ))|) := by
      intro ξ hξ
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      calc (ξ * (Real.log (1 - 1 / (p : ℝ)) : ℂ)).re
          ≤ ‖ξ * (Real.log (1 - 1 / (p : ℝ)) : ℂ)‖ := Complex.re_le_norm _
        _ = ‖ξ‖ * |Real.log (1 - 1 / (p : ℝ))| := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ Rrad * |Real.log (1 - 1 / (p : ℝ))| := mul_le_mul_of_nonneg_right hξ hlog_bd
    have hgap : 0 < kc_openRad R flat - Rrad := sub_pos.mpr (kc_rad_lt_openRad hR flat)
    let E1 := Real.exp (Rrad * |Real.log (1 - 1 / (p : ℝ))|)
    let E2 := Real.exp (Rrad * |1 / (p : ℝ) + Real.log (1 - 1 / (p : ℝ))|)
    let Cphi := 1 + (p : ℝ) * Rrad / (kc_openRad R flat - Rrad) + (1 / (kc_openRad R flat - Rrad)) + 1
    refine ⟨max 1 (max E2 (E1 * Cphi)), le_max_left _ _, ?_⟩
    intro b hdiv ξ hξ
    by_cases h1 : 2 < p ∧ (p : ℤ) ∣ b
    · simp only [kc_fac, if_pos hp, if_pos h1]
      refine le_trans ?_ ((le_max_left E2 _).trans (le_max_right 1 _))
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      calc (ξ * ((1 / (p : ℝ) + Real.log (1 - 1 / (p : ℝ)) : ℝ) : ℂ)).re
          ≤ ‖ξ * ((1 / (p : ℝ) + Real.log (1 - 1 / (p : ℝ)) : ℝ) : ℂ)‖ := Complex.re_le_norm _
        _ = ‖ξ‖ * |1 / (p : ℝ) + Real.log (1 - 1 / (p : ℝ))| := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ Rrad * |1 / (p : ℝ) + Real.log (1 - 1 / (p : ℝ))| :=
            mul_le_mul_of_nonneg_right hξ (abs_nonneg _)
    · simp only [kc_fac, if_pos hp, if_neg h1]
      refine le_trans ?_ ((le_max_right E2 _).trans (le_max_right 1 _))
      rw [norm_mul]
      have hPhi_le : ‖kc_PhiC flat b ξ p‖ ≤ Cphi := by
        by_cases h2 : 2 < p ∧ ¬ ((p : ℤ) ∣ b)
        · simp only [kc_PhiC, if_pos h2]
          have hp2' : 1 ≤ (p : ℝ) - 2 := by
            have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2.1
            linarith
          have hp1_le : ‖(p : ℂ) - 1‖ ≤ (p : ℝ) := by
            rw [show (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
            linarith
          have hp2_ge' : 1 ≤ ‖(p : ℂ) - 2‖ := by
            rw [show (p : ℂ) - 2 = (((p : ℝ) - 2 : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
            linarith
          cases flat with
          | true =>
            simp only [ite_true]
            have hden : kc_openRad R true - Rrad ≤ ‖((p : ℂ) - 2) * (p : ℂ)‖ := by
              rw [norm_mul, Complex.norm_natCast]
              have h1' : kc_openRad R true - Rrad = 1 := by
                simp only [kc_openRad, Rrad, kc_rad, ite_true]; ring
              rw [h1']
              have : (1 : ℝ) ≤ (p : ℝ) := by linarith
              nlinarith
            calc ‖1 + ((p : ℂ) - 1) * ξ / (((p : ℂ) - 2) * (p : ℂ))‖
                ≤ 1 + ‖((p : ℂ) - 1) * ξ‖ / ‖((p : ℂ) - 2) * (p : ℂ)‖ := by
                  rw [← norm_div]; exact (norm_add_le _ _).trans (by rw [norm_one])
              _ ≤ 1 + ((p : ℝ) * Rrad) / (kc_openRad R true - Rrad) := by
                  gcongr
                  rw [norm_mul]
                  exact mul_le_mul hp1_le hξ (norm_nonneg _) (by positivity)
              _ ≤ Cphi := by
                  dsimp only [Cphi]
                  have hnn : 0 ≤ 1 / (kc_openRad R true - Rrad) := by positivity
                  linarith
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            have hRltp : R < (p : ℝ) := by
              by_contra hle; exact h2.2 (hdiv rfl p hp (not_lt.mp hle))
            have hpRle : (kc_pR R : ℝ) ≤ (p : ℝ) := by exact_mod_cast kc_pR_le_of_prime_gt hp hRltp
            have hpx : kc_openRad R false - Rrad ≤ ‖(p : ℂ) - ξ‖ := by
              have h1' := norm_sub_norm_le (p : ℂ) ξ
              rw [Complex.norm_natCast] at h1'
              simp only [kc_openRad, Bool.false_eq_true, ite_false]
              linarith
            have hden : kc_openRad R false - Rrad ≤ ‖((p : ℂ) - 2) * ((p : ℂ) - ξ)‖ := by
              rw [norm_mul]
              nlinarith [hgap]
            calc ‖1 + ((p : ℂ) - 1) * ξ / (((p : ℂ) - 2) * ((p : ℂ) - ξ))‖
                ≤ 1 + ‖((p : ℂ) - 1) * ξ‖ / ‖((p : ℂ) - 2) * ((p : ℂ) - ξ)‖ := by
                  rw [← norm_div]; exact (norm_add_le _ _).trans (by rw [norm_one])
              _ ≤ 1 + ((p : ℝ) * Rrad) / (kc_openRad R false - Rrad) := by
                  gcongr
                  rw [norm_mul]
                  exact mul_le_mul hp1_le hξ (norm_nonneg _) (by positivity)
              _ ≤ Cphi := by
                  dsimp only [Cphi]
                  have hnn : 0 ≤ 1 / (kc_openRad R false - Rrad) := by positivity
                  linarith
        · by_cases hp2eq : p = 2
          · by_cases hev : Even b
            · simp only [kc_PhiC, ite_eq_right h2, ite_eq_left hp2eq, ite_eq_left hev, norm_one]
              dsimp only [Cphi]
              have hnn1 : 0 ≤ (p : ℝ) * Rrad / (kc_openRad R flat - Rrad) := by positivity
              have hnn2 : 0 ≤ 1 / (kc_openRad R flat - Rrad) := by positivity
              linarith
            · simp only [kc_PhiC, ite_eq_right h2, ite_eq_left hp2eq, ite_eq_right hev]
              cases flat with
              | true =>
                simp only [ite_true, norm_div, norm_one, Complex.norm_ofNat]
                dsimp only [Cphi]
                have h0 : 0 ≤ (p : ℝ) * Rrad / (kc_openRad R true - Rrad) := by positivity
                have h1' : 0 ≤ 1 / (kc_openRad R true - Rrad) := by positivity
                linarith
              | false =>
                simp only [Bool.false_eq_true, ite_false, norm_div, norm_one]
                have hndiv2 : ¬ ((2 : ℤ) ∣ b) := by simpa [even_iff_two_dvd] using hev
                have hRlt2 : R < (2 : ℝ) := by
                  by_contra hle; exact hndiv2 (hdiv rfl 2 Nat.prime_two (not_lt.mp hle))
                have hpRle2 : (kc_pR R : ℝ) ≤ 2 := by
                  exact_mod_cast kc_pR_le_of_prime_gt Nat.prime_two hRlt2
                have h2x : kc_openRad R false - Rrad ≤ ‖(2 : ℂ) - ξ‖ := by
                  have h1' := norm_sub_norm_le (2 : ℂ) ξ
                  norm_num at h1'
                  simp only [kc_openRad, Bool.false_eq_true, ite_false]
                  linarith
                calc 1 / ‖(2 : ℂ) - ξ‖ ≤ 1 / (kc_openRad R false - Rrad) :=
                      one_div_le_one_div_of_le hgap h2x
                  _ ≤ Cphi := by
                      dsimp only [Cphi]
                      have hnn : 0 ≤ (p : ℝ) * Rrad / (kc_openRad R false - Rrad) := by positivity
                      linarith
          · simp only [kc_PhiC, ite_eq_right h2, ite_eq_right hp2eq, norm_one]
            dsimp only [Cphi]
            have hnn1 : 0 ≤ (p : ℝ) * Rrad / (kc_openRad R flat - Rrad) := by positivity
            have hnn2 : 0 ≤ 1 / (kc_openRad R flat - Rrad) := by positivity
            linarith
      exact mul_le_mul (hexp_log ξ hξ) hPhi_le (norm_nonneg _) (Real.exp_pos _).le
  · refine ⟨1, le_refl 1, ?_⟩
    intro _ _ _ _
    simp [kc_fac, if_neg hp]

/-- Main theorem of `EulerAnalytic`: holomorphicity on `Metric.ball 0 (kc_openRad R flat)` and
uniform upper bound `K1` on `Metric.closedBall 0 (kc_rad R flat)`, independent of `b`. -/
theorem kc_euler_analytic_and_bounded (R : ℝ) (hR : 0 < R) (flat : Bool) :
    ∃ K1 : ℝ, 1 ≤ K1 ∧
      ∀ b : ℤ, b ≠ 0 →
        (flat = false → ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ b) →
        ∃ G : ℂ → ℂ,
          (∀ ξ ∈ Metric.ball (0 : ℂ) (kc_openRad R flat),
            Filter.Tendsto (fun y : ℕ => kc_GpartC flat b ξ y) Filter.atTop (nhds (G ξ))) ∧
          DifferentiableOn ℂ
            (fun ξ => Complex.exp (ξ * (kc_sb b : ℂ)) * G ξ / Complex.Gamma (1 + ξ))
            (Metric.ball (0 : ℂ) (kc_openRad R flat)) ∧
          (∀ ξ : ℂ, ‖ξ‖ ≤ kc_rad R flat →
            ‖Complex.exp (ξ * (kc_sb b : ℂ)) * G ξ / Complex.Gamma (1 + ξ)‖ ≤ K1) := by
  let Rrad := kc_rad R flat
  let Ropen := kc_openRad R flat
  have hRrad_pos : 0 < Rrad := kc_rad_pos hR flat
  have hRrad_lt : Rrad < Ropen := kc_rad_lt_openRad hR flat
  -- Choose a uniform tail threshold N0 independent of b
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max 4 (2 * Rrad))
  -- Uniform finite-head bound on ∏_{p < N0} ‖kc_fac flat b ξ p‖
  have hpref_ex : ∀ p : ℕ, ∃ M : ℝ, 1 ≤ M ∧ ∀ b : ℤ,
      (flat = false → ∀ q : ℕ, Nat.Prime q → (q : ℝ) ≤ R → (q : ℤ) ∣ b) →
      ∀ ξ : ℂ, ‖ξ‖ ≤ Rrad → ‖kc_fac flat b ξ p‖ ≤ M :=
    fun p => kc_fac_pointwise_bound hR flat p
  choose Mfac hMfac_ge1 hMfac_bd using hpref_ex
  let C_tail : ℝ := 4 * Rrad ^ 2 + 4 * Rrad + 4 * Rrad * (1 + 2 * Rrad) + 16 * Rrad ^ 2
  have hC_tail_nn : 0 ≤ C_tail := by positivity
  have hsum_sq : Summable (fun n : ℕ => C_tail * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left C_tail
  let K_prod : ℝ := (∏ p ∈ Finset.range N0, Mfac p) * Real.exp (∑' n : ℕ, C_tail * (1 / (n : ℝ) ^ 2))
  -- Uniform bound on ‖(Complex.Gamma (1 + ξ))⁻¹‖ on closedBall 0 Rrad
  have hΓ_diff : Differentiable ℂ (fun ξ : ℂ => (Complex.Gamma (1 + ξ))⁻¹) :=
    Complex.differentiable_one_div_Gamma.comp ((differentiable_const (1 : ℂ)).add differentiable_id)
  obtain ⟨K_Γ, hK_Γ⟩ := (isCompact_closedBall (0 : ℂ) Rrad).exists_bound_of_continuousOn
    hΓ_diff.continuous.continuousOn
  let K1 : ℝ := max 1 (K_prod * max 0 K_Γ)
  refine ⟨K1, le_max_left _ _, ?_⟩
  intro b hb hdiv
  -- 1. Locally uniform product convergence of `kc_fac flat b ξ p` on `ball 0 Ropen`
  have hU_open : IsOpen (Metric.ball (0 : ℂ) Ropen) := Metric.isOpen_ball
  have hprod : HasProdLocallyUniformlyOn (fun p ξ => kc_fac flat b ξ p)
      (fun ξ => ∏' p : ℕ, kc_fac flat b ξ p) (Metric.ball (0 : ℂ) Ropen) := by
    apply hasProdLocallyUniformlyOn_of_forall_compact hU_open
    intro K hKU hK
    obtain ⟨RK, hRK, hzRK⟩ := hK.isBounded.exists_pos_norm_le
    obtain ⟨NK, hNK⟩ := exists_nat_gt (max 4 (2 * RK))
    let CK : ℝ := 4 * RK ^ 2 + 4 * RK + 4 * RK * (1 + 2 * RK) + 16 * RK ^ 2
    have hsumK : Summable (fun n : ℕ => CK * (1 / (n : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left CK
    have hbdK : ∀ᶠ p : ℕ in Filter.atTop, ∀ ξ ∈ K,
        ‖kc_fac flat b ξ p - 1‖ ≤ CK * (1 / (p : ℝ) ^ 2) := by
      filter_upwards [Filter.eventually_ge_atTop NK] with p hp ξ hξK
      have hp' : (NK : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hp4 : 4 < (p : ℝ) := (le_max_left _ _).trans_lt (hNK.trans_le hp')
      have hpR : 2 * RK < (p : ℝ) := (le_max_right _ _).trans_lt (hNK.trans_le hp')
      exact kc_fac_tail_bound hRK.le flat b hp4 hpR (hzRK ξ hξK)
    have h := Summable.hasProdUniformlyOn_nat_one_add
      (f := fun p ξ => kc_fac flat b ξ p - 1) hK hsumK hbdK
      (fun p => ((kc_fac_differentiableOn hR flat hdiv p).continuousOn.mono hKU).sub continuousOn_const)
    simpa only [add_sub_assoc, add_comm (1 : ℂ), sub_add_cancel] using h
  have hH_loc := hprod.tendstoLocallyUniformlyOn_finsetRange
  let H : ℂ → ℂ := fun ξ => ∏' p : ℕ, kc_fac flat b ξ p
  have hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) Ropen) :=
    hH_loc.differentiableOn
      (Filter.Eventually.of_forall fun _ =>
        DifferentiableOn.fun_finsetProd fun p _ => kc_fac_differentiableOn hR flat hdiv p)
      hU_open
  let G : ℂ → ℂ := fun ξ => Complex.exp (-(ξ * (kc_sb b : ℂ))) * H ξ
  refine ⟨G, ?_, ?_, ?_⟩
  · -- Convergence of `kc_GpartC flat b ξ y → G ξ` on `ball 0 Ropen`
    intro ξ hξ
    have hlimH : Filter.Tendsto (fun y : ℕ => ∏ p ∈ Finset.range y, kc_fac flat b ξ p)
        Filter.atTop (nhds (H ξ)) := hH_loc.tendsto_at hξ
    have hlimG : Filter.Tendsto
        (fun y : ℕ => Complex.exp (-(ξ * (kc_sb b : ℂ))) * ∏ p ∈ Finset.range y, kc_fac flat b ξ p)
        Filter.atTop (nhds (G ξ)) := hlimH.const_mul _
    refine hlimG.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop b.natAbs] with y hy
    rw [← exp_sb_mul_GpartC_eq_prod_fac flat hb ξ hy, ← mul_assoc, ← Complex.exp_add]
    simp
  · -- Holomorphicity of `exp(ξ * sb b) * G ξ / Γ(1 + ξ)` = `H ξ / Γ(1 + ξ)`
    have heq : Set.EqOn
        (fun ξ => Complex.exp (ξ * (kc_sb b : ℂ)) * G ξ / Complex.Gamma (1 + ξ))
        (fun ξ => H ξ * (Complex.Gamma (1 + ξ))⁻¹)
        (Metric.ball (0 : ℂ) Ropen) := by
      intro ξ _
      dsimp only [G]
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul, div_eq_mul_inv]
    exact (hH_diff.mul hΓ_diff.differentiableOn).congr heq
  · -- Uniform bound `‖exp(ξ * sb b) * G ξ / Γ(1 + ξ)‖ ≤ K1` for `‖ξ‖ ≤ Rrad`
    intro ξ hξ
    have hξ_mem : ξ ∈ Metric.ball (0 : ℂ) Ropen := by
      simpa [Metric.mem_ball, dist_zero_right] using hξ.trans_lt hRrad_lt
    have heq : Complex.exp (ξ * (kc_sb b : ℂ)) * G ξ / Complex.Gamma (1 + ξ) =
        H ξ * (Complex.Gamma (1 + ξ))⁻¹ := by
      dsimp only [G]
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul, div_eq_mul_inv]
    rw [heq, norm_mul]
    have hH_le : ‖H ξ‖ ≤ K_prod := by
      have hlim_norm : Filter.Tendsto
          (fun y : ℕ => ‖∏ p ∈ Finset.range y, kc_fac flat b ξ p‖)
          Filter.atTop (nhds ‖H ξ‖) := (hH_loc.tendsto_at hξ_mem).norm
      refine le_of_tendsto hlim_norm ?_
      filter_upwards [Filter.eventually_ge_atTop N0] with y hy
      rw [norm_prod]
      have hsplit : ∏ p ∈ Finset.range y, ‖kc_fac flat b ξ p‖ =
          (∏ p ∈ Finset.range N0, ‖kc_fac flat b ξ p‖) *
          (∏ p ∈ Finset.Ico N0 y, ‖kc_fac flat b ξ p‖) := by
        rw [← Finset.prod_union (Finset.disjoint_left.mpr fun p hp1 hp2 => by
          simp only [Finset.mem_range, Finset.mem_Ico] at hp1 hp2; omega)]
        congr 1; ext p; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hsplit]
      have h1 : ∏ p ∈ Finset.range N0, ‖kc_fac flat b ξ p‖ ≤ ∏ p ∈ Finset.range N0, Mfac p := by
        gcongr with p _
        exact hMfac_bd p b hdiv ξ hξ
      have h2 : ∏ p ∈ Finset.Ico N0 y, ‖kc_fac flat b ξ p‖ ≤
          Real.exp (∑' n : ℕ, C_tail * (1 / (n : ℝ) ^ 2)) := by
        have hstep : ∏ p ∈ Finset.Ico N0 y, ‖kc_fac flat b ξ p‖ ≤
            ∏ p ∈ Finset.Ico N0 y, Real.exp (C_tail * (1 / (p : ℝ) ^ 2)) := by
          gcongr with p hp
          simp only [Finset.mem_Ico] at hp
          have hp' : (N0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1
          have hp4 : 4 < (p : ℝ) := (le_max_left _ _).trans_lt (hN0.trans_le hp')
          have hpR : 2 * Rrad < (p : ℝ) := (le_max_right _ _).trans_lt (hN0.trans_le hp')
          have hsub := kc_fac_tail_bound hRrad_pos.le flat b hp4 hpR hξ
          calc ‖kc_fac flat b ξ p‖
              ≤ 1 + ‖kc_fac flat b ξ p - 1‖ := by
                have := norm_add_le (1 : ℂ) (kc_fac flat b ξ p - 1)
                simpa using this
            _ ≤ 1 + C_tail * (1 / (p : ℝ) ^ 2) := by linarith
            _ ≤ Real.exp (C_tail * (1 / (p : ℝ) ^ 2)) := by
                have := Real.add_one_le_exp (C_tail * (1 / (p : ℝ) ^ 2))
                linarith
        rw [← Real.exp_sum] at hstep
        refine hstep.trans (Real.exp_le_exp.mpr ?_)
        exact hsum_sq.sum_le_tsum (Finset.Ico N0 y) (fun n _ => by positivity)
      exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (Finset.prod_nonneg fun p _ => (zero_le_one.trans (hMfac_ge1 p)))
    have hΓ_le : ‖(Complex.Gamma (1 + ξ))⁻¹‖ ≤ max 0 K_Γ := by
      have hmem : ξ ∈ Metric.closedBall (0 : ℂ) Rrad := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hξ
      exact (hK_Γ ξ hmem).trans (le_max_right 0 K_Γ)
    have hK_prod_nn : 0 ≤ K_prod :=
      mul_nonneg (Finset.prod_nonneg fun p _ => zero_le_one.trans (hMfac_ge1 p)) (Real.exp_pos _).le
    exact (mul_le_mul hH_le hΓ_le (norm_nonneg _) hK_prod_nn).trans (le_max_right 1 _)

end
end KcOmegaSDCoeff
