import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

-- Source: KcOmegaSelbergDelangeCoeff.EulerAnalytic by caciniep.
section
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

  obtain ⟨N0, hN0⟩ := exists_nat_gt (max 4 (2 * Rrad))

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

  have hΓ_diff : Differentiable ℂ (fun ξ : ℂ => (Complex.Gamma (1 + ξ))⁻¹) :=
    Complex.differentiable_one_div_Gamma.comp ((differentiable_const (1 : ℂ)).add differentiable_id)
  obtain ⟨K_Γ, hK_Γ⟩ := (isCompact_closedBall (0 : ℂ) Rrad).exists_bound_of_continuousOn
    hΓ_diff.continuous.continuousOn
  let K1 : ℝ := max 1 (K_prod * max 0 K_Γ)
  refine ⟨K1, le_max_left _ _, ?_⟩
  intro b hb hdiv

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
  ·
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
  ·
    have heq : Set.EqOn
        (fun ξ => Complex.exp (ξ * (kc_sb b : ℂ)) * G ξ / Complex.Gamma (1 + ξ))
        (fun ξ => H ξ * (Complex.Gamma (1 + ξ))⁻¹)
        (Metric.ball (0 : ℂ) Ropen) := by
      intro ξ _
      dsimp only [G]
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul, div_eq_mul_inv]
    exact (hH_diff.mul hΓ_diff.differentiableOn).congr heq
  ·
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

end

-- Source: KcOmegaSelbergDelangeCoeff.SDZetaPow by caciniep.
section
namespace KcOmegaSD

open Complex Real Filter MeasureTheory Set Topology
open scoped BigOperators Interval

noncomputable section

lemma grh_from_main : Goldbach.GRH := fun q _ χ s hpos hlt hzero =>
  LFunction_eq_zero_re q χ s hpos hlt hzero

def regZeta (s : ℂ) : ℂ := Goldbach.regularizedL (1 : DirichletCharacter ℂ 1) s

lemma regZeta_eq_triv (s : ℂ) : regZeta s = DirichletCharacter.LFunctionTrivChar₁ 1 s := by
  simp [regZeta, Goldbach.regularizedL]

lemma regZeta_apply_one : regZeta 1 = 1 := by
  rw [regZeta_eq_triv, DirichletCharacter.LFunctionTrivChar₁]
  simp

lemma regZeta_of_ne_one {s : ℂ} (hs : s ≠ 1) : regZeta s = (s - 1) * riemannZeta s := by
  rw [regZeta_eq_triv, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]
  change (s - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s = (s - 1) * riemannZeta s
  rw [DirichletCharacter.LFunction_modOne_eq]

lemma analytic_regZeta : AnalyticOnNhd ℂ regZeta Set.univ :=
  Goldbach.analytic_regularizedL (1 : DirichletCharacter ℂ 1)

lemma differentiable_regZeta : Differentiable ℂ regZeta := fun s =>
  (analytic_regZeta s (Set.mem_univ s)).differentiableAt

lemma regZeta_ne_zero {s : ℂ} (hs : 1 / 2 < s.re) : regZeta s ≠ 0 := by
  intro hzero
  have hre := Goldbach.regularizedL_zero_line (1 : DirichletCharacter ℂ 1) grh_from_main
    (by linarith) hzero
  linarith

lemma differentiableOn_logDeriv_regZeta :
    DifferentiableOn ℂ (logDeriv regZeta) {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  have hd : DifferentiableAt ℂ regZeta s := differentiable_regZeta s
  have hdd : DifferentiableAt ℂ (deriv regZeta) s :=
    (analytic_regZeta s (Set.mem_univ s)).deriv.differentiableAt
  exact (hdd.div hd (regZeta_ne_zero hs)).differentiableWithinAt

lemma differentiableAt_logDeriv_regZeta {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (logDeriv regZeta) s :=
  (differentiableOn_logDeriv_regZeta s hs).differentiableAt
    (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hs)

lemma continuousOn_logDeriv_regZeta :
    ContinuousOn (logDeriv regZeta) {s : ℂ | 1 / 2 < s.re} :=
  differentiableOn_logDeriv_regZeta.continuousOn

def logRegZeta (s : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (s - 1) * logDeriv regZeta (1 + (t : ℂ) * (s - 1))

lemma logRegZeta_one : logRegZeta 1 = 0 := by
  simp [logRegZeta]

lemma hasDerivAt_comp_real {f : ℂ → ℂ} {h : ℝ → ℂ} {f' h' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' (h t)) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun u : ℝ => f (h u)) (f' * h') t := by
  have h1 : HasDerivAt (f ∘ h) ((ContinuousLinearMap.toSpanSingleton ℂ f') h') t :=
    (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hh
  simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    mul_comm] using h1

private lemma seg_re_gt_half {s : ℂ} (hs : 1 / 2 < s.re) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / 2 < (1 + (t : ℂ) * (s - 1)).re := by
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, sub_re, zero_mul, sub_zero]
  by_cases ht : t = 0
  · subst ht; norm_num
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    nlinarith

private lemma hasDerivAt_logRegZeta_integrand {s : ℂ} (hs : 1 / 2 < s.re) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivAt (fun z : ℂ => (z - 1) * logDeriv regZeta (1 + (t : ℂ) * (z - 1)))
      (logDeriv regZeta (1 + (t : ℂ) * (s - 1)) +
        (s - 1) * (t : ℂ) * deriv (logDeriv regZeta) (1 + (t : ℂ) * (s - 1))) s := by
  have hw : 1 / 2 < (1 + (t : ℂ) * (s - 1)).re := seg_re_gt_half hs ht0 ht1
  have hsub : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const 1
  have hlin : HasDerivAt (fun z : ℂ => 1 + (t : ℂ) * (z - 1)) (t : ℂ) s := by
    simpa only [mul_one] using (hsub.const_mul (t : ℂ)).const_add (1 : ℂ)
  have hcomp : HasDerivAt (fun z : ℂ => logDeriv regZeta (1 + (t : ℂ) * (z - 1)))
      (deriv (logDeriv regZeta) (1 + (t : ℂ) * (s - 1)) * (t : ℂ)) s := by
    have h1 := HasDerivAt.comp (h := fun z : ℂ => 1 + (t : ℂ) * (z - 1)) s
      (differentiableAt_logDeriv_regZeta hw).hasDerivAt hlin
    simpa only [Function.comp_def] using h1
  convert hsub.mul hcomp using 1
  ring

private lemma continuousOn_deriv_logDeriv_regZeta :
    ContinuousOn (deriv (logDeriv regZeta)) {w : ℂ | 1 / 2 < w.re} := by
  intro w hw
  have ha : AnalyticAt ℂ (logDeriv regZeta) w :=
    differentiableOn_logDeriv_regZeta.analyticAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw)
  exact ha.deriv.continuousAt.continuousWithinAt

private lemma integral_logRegZeta_deriv_eq {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) :
    (∫ t in (0 : ℝ)..1,
      (logDeriv regZeta (1 + (t : ℂ) * (s₀ - 1)) +
        (s₀ - 1) * (t : ℂ) * deriv (logDeriv regZeta) (1 + (t : ℂ) * (s₀ - 1)))) =
      logDeriv regZeta s₀ := by
  have hmap : Set.MapsTo (fun t : ℝ => 1 + (t : ℂ) * (s₀ - 1)) (Set.Icc 0 1) {w : ℂ | 1 / 2 < w.re} :=
    fun t ht => seg_re_gt_half hs₀ ht.1 ht.2
  have hlin_cont : ContinuousOn (fun t : ℝ => 1 + (t : ℂ) * (s₀ - 1)) (Set.Icc 0 1) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  have hF'_cont : ContinuousOn
      (fun t : ℝ => logDeriv regZeta (1 + (t : ℂ) * (s₀ - 1)) +
        (s₀ - 1) * (t : ℂ) * deriv (logDeriv regZeta) (1 + (t : ℂ) * (s₀ - 1)))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_logDeriv_regZeta.comp hlin_cont hmap).add
      ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
        (continuousOn_deriv_logDeriv_regZeta.comp hlin_cont hmap))
  have hderiv_t : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => (u : ℂ) * logDeriv regZeta (1 + (u : ℂ) * (s₀ - 1)))
        (logDeriv regZeta (1 + (t : ℂ) * (s₀ - 1)) +
          (s₀ - 1) * (t : ℂ) * deriv (logDeriv regZeta) (1 + (t : ℂ) * (s₀ - 1))) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hw : 1 / 2 < (1 + (t : ℂ) * (s₀ - 1)).re := seg_re_gt_half hs₀ ht.1 ht.2
    have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun u : ℝ => 1 + (u : ℂ) * (s₀ - 1)) (s₀ - 1) t := by
      simpa only [one_mul] using (hof.mul_const (s₀ - 1)).const_add (1 : ℂ)
    have hg_comp : HasDerivAt (fun u : ℝ => logDeriv regZeta (1 + (u : ℂ) * (s₀ - 1)))
        (deriv (logDeriv regZeta) (1 + (t : ℂ) * (s₀ - 1)) * (s₀ - 1)) t :=
      hasDerivAt_comp_real (differentiableAt_logDeriv_regZeta hw).hasDerivAt hlin
    convert hof.mul hg_comp using 1
    ring
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t hF'_cont.intervalIntegrable
  simpa using heq

theorem hasDerivAt_logRegZeta {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) :
    HasDerivAt logRegZeta (logDeriv regZeta s₀) s₀ := by
  let δ : ℝ := (s₀.re - 1 / 2) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hre_ball : ∀ s ∈ Metric.closedBall s₀ δ, 1 / 2 + δ ≤ s.re := by
    intro s hs
    have h1 : |s.re - s₀.re| ≤ δ := by
      calc |s.re - s₀.re| = |(s - s₀).re| := by simp
        _ ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
        _ ≤ δ := mem_closedBall_iff_norm.mp hs
    dsimp only [δ] at h1 ⊢
    linarith [(abs_le.mp h1).1]
  let F : ℂ → ℝ → ℂ := fun s t => (s - 1) * logDeriv regZeta (1 + (t : ℂ) * (s - 1))
  let F' : ℂ → ℝ → ℂ := fun s t =>
    logDeriv regZeta (1 + (t : ℂ) * (s - 1)) +
      (s - 1) * (t : ℂ) * deriv (logDeriv regZeta) (1 + (t : ℂ) * (s - 1))
  let K : Set ℂ := (fun p : ℂ × ℝ => 1 + (p.2 : ℂ) * (p.1 - 1)) ''
      (Metric.closedBall s₀ δ ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_cpt : IsCompact K :=
    ((isCompact_closedBall s₀ δ).prod isCompact_Icc).image
      (continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul
        (continuous_fst.sub continuous_const)))
  have hK_sub : K ⊆ {w : ℂ | 1 / 2 < w.re} := by
    rintro w ⟨⟨s, t⟩, ⟨hs, ht0, ht1⟩, rfl⟩
    have hsre : 1 / 2 < s.re := by linarith [hre_ball s hs]
    exact seg_re_gt_half hsre ht0 ht1
  obtain ⟨M1, hM1⟩ := hK_cpt.exists_bound_of_continuousOn (continuousOn_logDeriv_regZeta.mono hK_sub)
  obtain ⟨M2, hM2⟩ := hK_cpt.exists_bound_of_continuousOn (continuousOn_deriv_logDeriv_regZeta.mono hK_sub)
  let B : ℝ := max M1 0 + (‖s₀ - 1‖ + δ) * max M2 0
  have hF_deriv : ∀ s ∈ Metric.ball s₀ δ, ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun z => F z t) (F' s t) s := by
    intro s hs t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hsre : 1 / 2 < s.re := by linarith [hre_ball s (Metric.ball_subset_closedBall hs)]
    exact hasDerivAt_logRegZeta_integrand hsre ht.1 ht.2
  have hF'_bound : ∀ s ∈ Metric.ball s₀ δ, ∀ t ∈ Set.uIcc (0 : ℝ) 1, ‖F' s t‖ ≤ B := by
    intro s hs t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hwK : 1 + (t : ℂ) * (s - 1) ∈ K := ⟨⟨s, t⟩, ⟨Metric.ball_subset_closedBall hs, ht⟩, rfl⟩
    have hg1 : ‖logDeriv regZeta (1 + (t : ℂ) * (s - 1))‖ ≤ max M1 0 :=
      (hM1 _ hwK).trans (le_max_left _ _)
    have hg2 : ‖deriv (logDeriv regZeta) (1 + (t : ℂ) * (s - 1))‖ ≤ max M2 0 :=
      (hM2 _ hwK).trans (le_max_left _ _)
    have hs1 : ‖s - 1‖ ≤ ‖s₀ - 1‖ + δ := by
      have h1 : ‖s - s₀‖ ≤ δ := (mem_ball_iff_norm.mp hs).le
      calc ‖s - 1‖ = ‖(s - s₀) + (s₀ - 1)‖ := by ring_nf
        _ ≤ ‖s - s₀‖ + ‖s₀ - 1‖ := norm_add_le _ _
        _ ≤ ‖s₀ - 1‖ + δ := by linarith
    have ht_norm : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
    calc ‖F' s t‖
        ≤ ‖logDeriv regZeta (1 + (t : ℂ) * (s - 1))‖ +
            ‖(s - 1) * (t : ℂ) * deriv (logDeriv regZeta) (1 + (t : ℂ) * (s - 1))‖ :=
          norm_add_le _ _
      _ = ‖logDeriv regZeta (1 + (t : ℂ) * (s - 1))‖ +
            ‖s - 1‖ * ‖(t : ℂ)‖ * ‖deriv (logDeriv regZeta) (1 + (t : ℂ) * (s - 1))‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ max M1 0 + ((‖s₀ - 1‖ + δ) * 1) * max M2 0 := by gcongr
      _ = B := by dsimp only [B]; ring
  have hF_cont : ∀ s ∈ Metric.ball s₀ δ, ContinuousOn (fun t : ℝ => F s t) (Set.uIcc 0 1) := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one]
    have hsre : 1 / 2 < s.re := by linarith [hre_ball s (Metric.ball_subset_closedBall hs)]
    refine continuousOn_const.mul
      (continuousOn_logDeriv_regZeta.comp ?_ (fun t ht => seg_re_gt_half hsre ht.1 ht.2))
    exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  have hF'_cont : ContinuousOn (fun t : ℝ => F' s₀ t) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have hmap : Set.MapsTo (fun t : ℝ => 1 + (t : ℂ) * (s₀ - 1)) (Set.Icc 0 1) {w : ℂ | 1 / 2 < w.re} :=
      fun t ht => seg_re_gt_half hs₀ ht.1 ht.2
    have hlin : ContinuousOn (fun t : ℝ => 1 + (t : ℂ) * (s₀ - 1)) (Set.Icc 0 1) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    exact (continuousOn_logDeriv_regZeta.comp hlin hmap).add
      ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
        (continuousOn_deriv_logDeriv_regZeta.comp hlin hmap))
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ hδ) fun s hs =>
      ((hF_cont s hs).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ((hF_cont s₀ (Metric.mem_ball_self hδ)).intervalIntegrable)
    ((hF'_cont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun t ht s hs => hF'_bound s hs t (Set.uIoc_subset_uIcc ht))
    (intervalIntegrable_const (μ := volume))
    (Filter.Eventually.of_forall fun t ht s hs => hF_deriv s hs t (Set.uIoc_subset_uIcc ht))
  rw [integral_logRegZeta_deriv_eq hs₀] at hmain
  exact hmain.2

lemma differentiableOn_logRegZeta :
    DifferentiableOn ℂ logRegZeta {s : ℂ | 1 / 2 < s.re} := fun _s hs =>
  (hasDerivAt_logRegZeta hs).differentiableAt.differentiableWithinAt

theorem exp_logRegZeta_eq_regZeta {s : ℂ} (hs : 1 / 2 < s.re) :
    Complex.exp (logRegZeta s) = regZeta s := by
  let q : ℝ → ℂ := fun t =>
    Complex.exp (logRegZeta (1 + (t : ℂ) * (s - 1))) / regZeta (1 + (t : ℂ) * (s - 1))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt q 0 t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    set w : ℂ := 1 + (t : ℂ) * (s - 1)
    have hw : 1 / 2 < w.re := seg_re_gt_half hs ht.1 ht.2
    have hne : regZeta w ≠ 0 := regZeta_ne_zero hw
    have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun u : ℝ => 1 + (u : ℂ) * (s - 1)) (s - 1) t := by
      simpa only [one_mul] using (hof.mul_const (s - 1)).const_add (1 : ℂ)
    have hlog : HasDerivAt (fun u : ℝ => logRegZeta (1 + (u : ℂ) * (s - 1)))
        (logDeriv regZeta w * (s - 1)) t :=
      hasDerivAt_comp_real (hasDerivAt_logRegZeta hw) hlin
    have hexp : HasDerivAt (fun u : ℝ => Complex.exp (logRegZeta (1 + (u : ℂ) * (s - 1))))
        (Complex.exp (logRegZeta w) * (logDeriv regZeta w * (s - 1))) t :=
      hlog.cexp
    have hreg : HasDerivAt (fun u : ℝ => regZeta (1 + (u : ℂ) * (s - 1)))
        (deriv regZeta w * (s - 1)) t :=
      hasDerivAt_comp_real (differentiable_regZeta w).hasDerivAt hlin
    have hdiv := hexp.div hreg hne
    have hzero :
        (Complex.exp (logRegZeta w) * (logDeriv regZeta w * (s - 1)) * regZeta w -
          Complex.exp (logRegZeta w) * (deriv regZeta w * (s - 1))) / (regZeta w) ^ 2 = 0 := by
      simp only [logDeriv, Pi.div_apply]
      field_simp [hne]
      ring
    rw [hzero] at hdiv
    exact hdiv
  have hconst : q 1 = q 0 := by
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at h0
    exact sub_eq_zero.mp h0.symm
  have hq0 : q 0 = 1 := by simp [q, logRegZeta_one, regZeta_apply_one]
  have hq1 : q 1 = Complex.exp (logRegZeta s) / regZeta s := by simp [q]
  rw [hq1, hq0] at hconst
  exact (div_eq_one_iff_eq (regZeta_ne_zero hs)).mp hconst

def primeLogSum (s : ℂ) : ℂ :=
  ∑' p : ℕ, if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-s)) else 0

lemma norm_log_one_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖Complex.log (1 - z)‖ ≤ 2 * ‖z‖ := by
  have h1 : ‖-z‖ ≤ 1 / 2 := by simpa using hz
  have h := Complex.norm_log_one_add_le (z := -z) (by linarith)
  rw [show (1 : ℂ) + -z = 1 - z by ring, norm_neg] at h
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    have hden : (1 / 2 : ℝ) ≤ 1 - ‖z‖ := by linarith
    exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; linarith)
  have hsq : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 ≤ ‖z‖ := by
    have hnn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
    have h2 : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ ≤ ‖z‖ ^ 2 * 2 := mul_le_mul_of_nonneg_left hinv hnn
    nlinarith [norm_nonneg z]
  linarith

lemma summable_primeLogSum {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : ℕ => if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-s)) else 0) := by
  have hsum : Summable (fun p : ℕ => (2 : ℝ) * (p : ℝ) ^ (-s.re)) :=
    (Real.summable_nat_rpow_inv.mpr hs).congr (fun p => by rw [Real.rpow_neg (Nat.cast_nonneg p), inv_eq_one_div])
      |>.mul_left 2
  refine Summable.of_norm_bounded_eventually_nat hsum ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with p hp
  split_ifs with hpr
  · rw [norm_neg]
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hnorm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
    have hle : (p : ℝ) ^ (-s.re) ≤ 1 / 2 := by
      calc (p : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hpR (by linarith)
        _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    rw [← hnorm]
    exact norm_log_one_sub_le (by rwa [hnorm])
  · rw [norm_zero]; positivity

lemma norm_primeLogSum_le_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    ‖primeLogSum s‖ ≤ 4 := by
  have hs1 : 1 < s.re := by linarith
  have hbound : ∀ p : ℕ, ‖if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-s)) else 0‖ ≤
      if 2 ≤ p then (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0 := by
    intro p
    split_ifs with hpr hp2 hp2
    · rw [norm_neg]
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hnorm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
      have hle2 : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hle12 : (p : ℝ) ^ (-(2 : ℝ)) ≤ 1 / 2 := by
        rw [Real.rpow_neg (by linarith), Real.rpow_two]
        have h4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
        exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; linarith)
      have h1 := norm_log_one_sub_le (hnorm.symm ▸ (hle2.trans hle12))
      rw [hnorm] at h1
      have hsq : (p : ℝ) ^ (-(2 : ℝ)) = 1 / ((p : ℝ) ^ 2) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_two, inv_eq_one_div]
      have htel : 1 / ((p : ℝ) ^ 2) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) :=
        one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
      calc ‖Complex.log (1 - (p : ℂ) ^ (-s))‖ ≤ 2 * (p : ℝ) ^ (-s.re) := h1
        _ ≤ 2 * (1 / ((p : ℝ) ^ 2)) := by linarith [hsq]
        _ ≤ 2 * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by linarith
        _ = 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
    · exfalso; exact hp2 hpr.two_le
    · rw [norm_zero]
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      exact div_nonneg (by norm_num) (by nlinarith)
    · rw [norm_zero]
  have htel_sum : HasSum (fun p : ℕ => if 2 ≤ p then (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0) 2 := by
    have hpart : ∀ N : ℕ, 2 ≤ N →
        ∑ p ∈ Finset.range N, (if 2 ≤ p then (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0) =
          2 - 2 / ((N : ℝ) - 1) := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base =>
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        norm_num
      | succ k hk ih =>
        rw [Finset.sum_range_succ, ih, ite_eq_left hk]
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        push_cast
        field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) - 1 ≠ 0 by linarith]
        ring
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun p => by
      split_ifs with hp2
      · have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        exact div_nonneg (by norm_num) (by nlinarith)
      · exact le_rfl)]
    have hlim : Tendsto (fun N : ℕ => (2 : ℝ) - 2 / ((N : ℝ) - 1)) atTop (nhds (2 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have h1 : Tendsto (fun N : ℕ => (N : ℝ) - 1) atTop atTop :=
        (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop).congr (fun _ => by ring)
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop h1
    rw [sub_zero] at hlim
    exact hlim.congr' (by filter_upwards [Filter.eventually_ge_atTop 2] with N hN; exact (hpart N hN).symm)
  calc ‖primeLogSum s‖
      ≤ ∑' p : ℕ, ‖if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-s)) else 0‖ :=
        norm_tsum_le_tsum_norm (summable_primeLogSum hs1).norm
    _ ≤ ∑' p : ℕ, (if 2 ≤ p then (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0) :=
        Summable.tsum_le_tsum hbound (summable_primeLogSum hs1).norm htel_sum.summable
    _ = 2 := htel_sum.tsum_eq
    _ ≤ 4 := by norm_num

theorem exp_primeLogSum_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (primeLogSum s) = riemannZeta s := by
  have hsum := summable_primeLogSum hs
  have hprod_nat : HasProd (fun p : ℕ => Complex.exp (if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-s)) else 0))
      (Complex.exp (primeLogSum s)) := hsum.hasSum.cexp
  have hsimp : (fun p : ℕ => Complex.exp (if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-s)) else 0)) =
      fun p : ℕ => if Nat.Prime p then (1 - (p : ℂ) ^ (-s))⁻¹ else 1 := by
    ext p
    split_ifs with hp
    · rw [Complex.exp_neg]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hne : (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := by
        intro h0
        have h1 : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
        have h2 : ‖(p : ℂ) ^ (-s)‖ = 1 := by rw [h1, norm_one]
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re] at h2
        have hlt : (p : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
        linarith
      rw [Complex.exp_log hne]
    · exact Complex.exp_zero
  rw [hsimp] at hprod_nat
  have heuler : HasProd (fun p : Nat.Primes => (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹) (riemannZeta s) :=
    riemannZeta_eulerProduct_hasProd hs

  have hprod_eq : HasProd (fun p : ℕ => if Nat.Prime p then (1 - (p : ℂ) ^ (-s))⁻¹ else 1) (riemannZeta s) := by
    rw [← hasProd_subtype_iff_of_mulSupport_subset (s := {p : ℕ | Nat.Prime p})]
    · exact heuler.congr (fun t => Finset.prod_congr rfl fun b _ => by
        have hbp : Nat.Prime (b : ℕ) := b.prop
        simp [hbp])
    · intro p hp
      simp only [Function.mem_mulSupport, ne_eq, Set.mem_ofPred_eq] at hp ⊢
      by_contra hnp
      exact hp (ite_eq_right hnp)
  exact hprod_nat.unique hprod_eq

theorem logRegZeta_eq_log_add_primeLogSum {s : ℂ} (hs : 1 < s.re) :
    logRegZeta s = Complex.log (s - 1) + primeLogSum s := by

  have hexp_one : ∀ w : ℂ, 1 < w.re →
      Complex.exp (logRegZeta w - Complex.log (w - 1) - primeLogSum w) = 1 := by
    intro w hw
    have hw_ne : w ≠ 1 := by intro h; rw [h] at hw; norm_num at hw
    have hsub_ne : w - 1 ≠ 0 := sub_ne_zero.mpr hw_ne
    have hreg := exp_logRegZeta_eq_regZeta (by linarith : 1 / 2 < w.re)
    have hpr := exp_primeLogSum_eq_riemannZeta hw
    have hz_ne : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hw
    rw [Complex.exp_sub, Complex.exp_sub, hreg, hpr, Complex.exp_log hsub_ne, regZeta_of_ne_one hw_ne]
    field_simp [hsub_ne, hz_ne]
  have hcont_prime : ContinuousOn primeLogSum {w : ℂ | 1 < w.re} := by
    intro w hw
    let σ₀ : ℝ := (1 + w.re) / 2
    have hσ₀ : 1 < σ₀ := by dsimp only [σ₀]; linarith [Set.mem_ofPred.mp hw]
    have hopen : IsOpen {z : ℂ | σ₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : {z : ℂ | σ₀ < z.re} ∈ 𝓝 w := hopen.mem_nhds (by
      change σ₀ < w.re; dsimp only [σ₀]; linarith [Set.mem_ofPred.mp hw])

    have hM_sum : Summable (fun p : ℕ => if 2 ≤ p then (2 : ℝ) * (p : ℝ) ^ (-σ₀) else 0) := by
      have h1 : Summable (fun p : ℕ => (2 : ℝ) * (p : ℝ) ^ (-σ₀)) :=
        ((Real.summable_nat_rpow_inv.mpr hσ₀).congr fun p => by
          rw [Real.rpow_neg (Nat.cast_nonneg p), inv_eq_one_div]).mul_left 2
      exact h1.of_nonneg_of_le (fun p => by split_ifs <;> positivity)
        (fun p => by split_ifs; exact le_rfl; positivity)
    have hcont_sub : ContinuousOn primeLogSum {z : ℂ | σ₀ < z.re} := by
      refine continuousOn_tsum (fun p => ?_) hM_sum (fun p z hz => ?_)
      · by_cases hp : Nat.Prime p
        · simp only [hp, ite_true]
          refine ContinuousOn.neg (ContinuousOn.clog ?_ ?_)
          · refine continuousOn_const.sub (ContinuousOn.cpow continuousOn_const continuousOn_id.neg ?_)
            intro z _; exact Or.inl (by exact_mod_cast hp.pos)
          · intro z hz
            left
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
            have hlt : ‖(p : ℂ) ^ (-z)‖ < 1 := by
              rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
              exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith [Set.mem_ofPred.mp hz])
            have hre := Complex.re_le_norm ((p : ℂ) ^ (-z))
            simp only [sub_re, one_re]
            linarith
        · simp only [hp, ite_false]; exact continuousOn_const
      · split_ifs with hp hp2 hp2
        · rw [norm_neg]
          have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
          have hnorm : ‖(p : ℂ) ^ (-z)‖ = (p : ℝ) ^ (-z.re) := by
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
          have hle1 : (p : ℝ) ^ (-z.re) ≤ (p : ℝ) ^ (-σ₀) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [Set.mem_ofPred.mp hz])
          have hle12 : (p : ℝ) ^ (-σ₀) ≤ 1 / 2 := by
            calc (p : ℝ) ^ (-σ₀) ≤ (2 : ℝ) ^ (-σ₀) := Real.rpow_le_rpow_of_nonpos (by norm_num) hpR (by linarith)
              _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 1 / 2 := by norm_num
          have hb := norm_log_one_sub_le (hnorm.symm ▸ (hle1.trans hle12))
          rw [hnorm] at hb
          linarith
        · exfalso; exact hp2 hp.two_le
        · rw [norm_zero]; positivity
        · rw [norm_zero]
    exact (hcont_sub.continuousAt hmem).continuousWithinAt
  have hcont_h : ContinuousOn (fun w : ℂ => logRegZeta w - Complex.log (w - 1) - primeLogSum w)
      {w : ℂ | 1 < w.re} := by
    refine ((differentiableOn_logRegZeta.continuousOn.mono (fun w hw => by dsimp at hw ⊢; linarith)).sub ?_).sub hcont_prime
    intro w hw
    have hlog_cont : ContinuousAt Complex.log (w - 1) :=
      (Complex.hasDerivAt_log (Or.inl (by simp only [sub_re, one_re]; linarith [Set.mem_ofPred.mp hw]))).continuousAt
    have hsub_cont : ContinuousAt (fun z : ℂ => z - 1) w := continuousAt_id.sub continuousAt_const
    exact (ContinuousAt.comp (g := Complex.log) (f := fun z : ℂ => z - 1) hlog_cont hsub_cont).continuousWithinAt

  have hconv : IsPreconnected {w : ℂ | 1 < w.re} := by
    have hcvx : Convex ℝ {w : ℂ | 1 < w.re} := convex_halfSpace_re_gt 1
    exact hcvx.isPreconnected

  have hreal_at_two : (logRegZeta 2 - Complex.log ((2 : ℂ) - 1) - primeLogSum 2).im = 0 := by

    have hlog1 : Complex.log ((2 : ℂ) - 1) = 0 := by norm_num
    have hreg_real : ∀ x : ℝ, 1 / 2 < x → (regZeta (x : ℂ)).im = 0 := by
      intro x hx
      by_cases hx1 : x = 1
      · subst hx1; simp [regZeta_apply_one]
      · have hxc : (x : ℂ) ≠ 1 := by exact_mod_cast hx1
        rw [regZeta_of_ne_one hxc]
        have hz_conj : starRingEnd ℂ (riemannZeta (x : ℂ)) = riemannZeta (x : ℂ) := by
          simpa using (riemannZeta_conj (x : ℂ)).symm
        have hmul_conj : starRingEnd ℂ (((x : ℂ) - 1) * riemannZeta (x : ℂ)) =
            ((x : ℂ) - 1) * riemannZeta (x : ℂ) := by
          rw [map_mul, map_sub, map_one, Complex.conj_ofReal, hz_conj]
        exact Complex.conj_eq_iff_im.mp hmul_conj
    have hlogd_real : ∀ x : ℝ, 1 / 2 < x → (logDeriv regZeta (x : ℂ)).im = 0 := by
      intro x hx
      have hconj_eq : ∀ z : ℂ, starRingEnd ℂ (regZeta z) = regZeta (starRingEnd ℂ z) := by
        intro z
        by_cases hz1 : z = 1
        · subst hz1; simp [regZeta_apply_one]
        · have hcz1 : starRingEnd ℂ z ≠ 1 := by
            intro h; exact hz1 (by simpa using congrArg (starRingEnd ℂ) h)
          rw [regZeta_of_ne_one hz1, regZeta_of_ne_one hcz1, map_mul, map_sub, map_one, riemannZeta_conj]
      have hd_conj : starRingEnd ℂ (deriv regZeta (x : ℂ)) = deriv regZeta (x : ℂ) := by
        have hd1 := (differentiable_regZeta (x : ℂ)).hasDerivAt
        have hd2 : HasDerivAt (fun t : ℝ => regZeta (t : ℂ)) (deriv regZeta (x : ℂ)) x :=
          hd1.comp_ofReal
        have hd3 : HasDerivAt (fun t : ℝ => starRingEnd ℂ (regZeta (t : ℂ)))
            (starRingEnd ℂ (deriv regZeta (x : ℂ))) x :=
          Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hd2
        have hfun : (fun t : ℝ => starRingEnd ℂ (regZeta (t : ℂ))) = fun t : ℝ => regZeta (t : ℂ) := by
          ext t; rw [hconj_eq, Complex.conj_ofReal]
        rw [hfun] at hd3
        exact hd3.unique hd2
      have hr_conj : starRingEnd ℂ (regZeta (x : ℂ)) = regZeta (x : ℂ) := by
        rw [hconj_eq, Complex.conj_ofReal]
      have hld_conj : starRingEnd ℂ (logDeriv regZeta (x : ℂ)) = logDeriv regZeta (x : ℂ) := by
        simp only [logDeriv, Pi.div_apply, map_div₀, hd_conj, hr_conj]
      exact Complex.conj_eq_iff_im.mp hld_conj
    have hLRZ_im : (logRegZeta 2).im = 0 := by
      unfold logRegZeta
      have hsub : ((2 : ℂ) - 1) = 1 := by norm_num
      rw [hsub]
      simp only [one_mul, mul_one]
      have hint : IntervalIntegrable (fun t : ℝ => logDeriv regZeta (1 + (t : ℂ))) volume 0 1 := by
        refine (continuousOn_logDeriv_regZeta.comp
          (continuous_const.add Complex.continuous_ofReal).continuousOn
          (fun t ht => by rw [Set.uIcc_of_le zero_le_one] at ht; simp; linarith [ht.1])).intervalIntegrable
      have him := Complex.imCLM.intervalIntegral_comp_comm hint
      change (Complex.imCLM (∫ t in (0 : ℝ)..1, logDeriv regZeta (1 + (t : ℂ)))) = 0
      rw [← him]
      have hzero_on : Set.EqOn (fun t : ℝ => Complex.imCLM (logDeriv regZeta (1 + (t : ℂ))))
          (fun _ => 0) (Set.uIcc 0 1) := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        change (logDeriv regZeta (1 + (t : ℂ))).im = 0
        have heq : (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) := by push_cast; ring
        rw [heq]
        exact hlogd_real (1 + t) (by linarith [ht.1])
      rw [intervalIntegral.integral_congr hzero_on, intervalIntegral.integral_zero]
    have hPL_im : (primeLogSum 2).im = 0 := by
      unfold primeLogSum
      have hsum := summable_primeLogSum (s := (2 : ℂ)) (by norm_num)
      have him := Complex.imCLM.map_tsum hsum
      change (Complex.imCLM (∑' p : ℕ, if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-(2 : ℂ))) else 0)) = 0
      rw [him]
      have hzero_fn : (fun p : ℕ =>
          Complex.imCLM (if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-(2 : ℂ))) else 0)) =
          fun _ => (0 : ℝ) := by
        ext p
        split_ifs with hp
        · change (-Complex.log (1 - (p : ℂ) ^ (-(2 : ℂ)))).im = 0
          rw [neg_im]
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          have hval : (1 : ℂ) - (p : ℂ) ^ (-(2 : ℂ)) = (((1 : ℝ) - (p : ℝ) ^ (-(2 : ℝ)) : ℝ) : ℂ) := by
            push_cast; congr 1
            rw [show -(2 : ℂ) = ((-(2 : ℝ) : ℝ) : ℂ) by norm_num, ← Complex.ofReal_natCast,
              Complex.ofReal_cpow (by linarith)]
          rw [hval, ← Complex.ofReal_log (by
            rw [Real.rpow_neg (by linarith), Real.rpow_two]
            have h4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
            have hinv : ((p : ℝ) ^ 2)⁻¹ ≤ 1 / 4 :=
              (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; linarith)
            linarith)]
          simp
        · simp
      rw [hzero_fn, tsum_zero]
    rw [hlog1, sub_zero, sub_im, hLRZ_im, hPL_im, sub_zero]
  have hzero_at_two : logRegZeta 2 - Complex.log ((2 : ℂ) - 1) - primeLogSum 2 = 0 := by
    have h1 := Complex.exp_eq_one_iff.mp (hexp_one 2 (by norm_num))
    obtain ⟨n, hn⟩ := h1
    have him := congrArg Complex.im hn
    rw [hreal_at_two] at him
    simp at him
    rw [hn, him]; simp

  let h : ℂ → ℂ := fun w => logRegZeta w - Complex.log (w - 1) - primeLogSum w
  have hclopen : {w : ℂ | 1 < w.re} ⊆ {w : ℂ | h w = 0} := by
    have hopen0 : IsOpen ({w : ℂ | 1 < w.re} ∩ {w : ℂ | ‖h w‖ < 1}) := by
      have ho1 : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      have hc : ContinuousOn (fun w => ‖h w‖) {w : ℂ | 1 < w.re} := hcont_h.norm
      exact hc.isOpen_inter_preimage ho1 (isOpen_Iio (a := (1 : ℝ)))
    have hopen1 : IsOpen ({w : ℂ | 1 < w.re} ∩ {w : ℂ | 1 < ‖h w‖}) := by
      have ho1 : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      have hc : ContinuousOn (fun w => ‖h w‖) {w : ℂ | 1 < w.re} := hcont_h.norm
      exact hc.isOpen_inter_preimage ho1 (isOpen_Ioi (a := (1 : ℝ)))
    have hval_dich : ∀ w : ℂ, 1 < w.re → h w = 0 ∨ 1 < ‖h w‖ := by
      intro w hw
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hexp_one w hw)
      by_cases hn0 : n = 0
      · left; dsimp only [h]; rw [hn, hn0]; simp
      · right
        dsimp only [h]
        have h2pi : ‖(2 : ℂ) * Real.pi‖ = 2 * Real.pi := by
          rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        rw [hn, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one, h2pi]
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
        nlinarith [Real.pi_gt_three]
    have hsub_u : {w : ℂ | 1 < w.re} ⊆ ({w : ℂ | 1 < w.re} ∩ {w : ℂ | ‖h w‖ < 1}) ∪
        ({w : ℂ | 1 < w.re} ∩ {w : ℂ | 1 < ‖h w‖}) := by
      intro w hw
      rcases hval_dich w hw with h0 | hgt
      · left; refine ⟨hw, ?_⟩; change ‖h w‖ < 1; rw [h0, norm_zero]; norm_num
      · right; exact ⟨hw, hgt⟩
    have hne0 : ({w : ℂ | 1 < w.re} ∩ ({w : ℂ | 1 < w.re} ∩ {w : ℂ | ‖h w‖ < 1})).Nonempty :=
      ⟨2, by norm_num, by norm_num, by change ‖h 2‖ < 1; rw [show h 2 = 0 from hzero_at_two, norm_zero]; norm_num⟩
    have hdisj : Disjoint ({w : ℂ | 1 < w.re} ∩ {w : ℂ | ‖h w‖ < 1})
        ({w : ℂ | 1 < w.re} ∩ {w : ℂ | 1 < ‖h w‖}) := by
      rw [Set.disjoint_left]
      rintro w ⟨_, hlt⟩ ⟨_, hgt⟩
      change ‖h w‖ < 1 at hlt
      change 1 < ‖h w‖ at hgt
      linarith
    have hempty : ¬ ({w : ℂ | 1 < w.re} ∩ ({w : ℂ | 1 < w.re} ∩ {w : ℂ | 1 < ‖h w‖})).Nonempty := by
      intro hne1
      obtain ⟨w, _, hw0, hw1⟩ := hconv _ _ hopen0 hopen1 hsub_u hne0 hne1
      exact Set.disjoint_left.mp hdisj hw0 hw1
    intro w hw
    rcases hval_dich w hw with h0 | hgt
    · exact h0
    · exfalso; exact hempty ⟨w, hw, hw, hgt⟩
  have hs0 : h s = 0 := hclopen hs
  dsimp only [h] at hs0
  linear_combination hs0

theorem norm_logRegZeta_le_log :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ t : ℝ), 3 / 4 ≤ σ → σ ≤ 2 →
      ‖logRegZeta (⟨σ, t⟩ : ℂ)‖ ≤ C * Real.log (4 + 2 * |t|) := by
  obtain ⟨C₀, hC₀_pos, hld⟩ := Goldbach.norm_logDeriv_regularizedL_le
  refine ⟨max 1 (10 * C₀ + 20), le_max_left _ _, fun σ t hσ1 hσ2 => ?_⟩

  have hftc : logRegZeta (⟨2, t⟩ : ℂ) - logRegZeta (⟨σ, t⟩ : ℂ) =
      ∫ u in σ..2, logDeriv regZeta (⟨u, t⟩ : ℂ) := by
    have hderiv : ∀ u ∈ Set.uIcc σ 2,
        HasDerivAt (fun x : ℝ => logRegZeta (⟨x, t⟩ : ℂ)) (logDeriv regZeta (⟨u, t⟩ : ℂ)) u := by
      intro u hu
      rw [Set.uIcc_of_le hσ2] at hu
      have hre : 1 / 2 < (⟨u, t⟩ : ℂ).re := by simp; linarith [hu.1]
      have hlin : HasDerivAt (fun x : ℝ => (⟨x, t⟩ : ℂ)) (1 : ℂ) u := by
        have h1 : (fun x : ℝ => (⟨x, t⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (t : ℂ) * Complex.I := by
          ext x; apply Complex.ext <;> simp
        rw [h1]
        exact Complex.ofRealCLM.hasDerivAt.add_const _
      have hcomp := hasDerivAt_comp_real (f := logRegZeta) (h := fun x : ℝ => (⟨x, t⟩ : ℂ))
        (hasDerivAt_logRegZeta hre) hlin
      simpa only [mul_one] using hcomp
    have hcont : ContinuousOn (fun u : ℝ => logDeriv regZeta (⟨u, t⟩ : ℂ)) (Set.uIcc σ 2) := by
      rw [Set.uIcc_of_le hσ2]
      refine continuousOn_logDeriv_regZeta.comp ?_ (fun u hu => by simp; linarith [hu.1])
      have h1 : (fun x : ℝ => (⟨x, t⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (t : ℂ) * Complex.I := by
        ext x; apply Complex.ext <;> simp
      rw [h1]
      exact (Complex.continuous_ofReal.add continuous_const).continuousOn
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable).symm
  have hlog_ge1 : 1 ≤ Real.log (4 + 2 * |t|) := by
    have h1 : Real.exp 1 ≤ 4 + 2 * |t| := by linarith [Real.exp_one_lt_d9, abs_nonneg t]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h1

  have h2_bd : ‖logRegZeta (⟨2, t⟩ : ℂ)‖ ≤ 10 * Real.log (4 + 2 * |t|) := by
    rw [logRegZeta_eq_log_add_primeLogSum (by change (1 : ℝ) < 2; norm_num)]
    have hpl : ‖primeLogSum (⟨2, t⟩ : ℂ)‖ ≤ 4 := norm_primeLogSum_le_of_two_le_re (by simp)
    have hnorm_sub : 1 ≤ ‖(⟨2, t⟩ : ℂ) - 1‖ ∧ ‖(⟨2, t⟩ : ℂ) - 1‖ ≤ 4 + 2 * |t| := by
      have heq : (⟨2, t⟩ : ℂ) - 1 = (⟨1, t⟩ : ℂ) := by apply Complex.ext <;> simp; norm_num
      rw [heq]
      constructor
      · calc (1 : ℝ) = |(⟨1, t⟩ : ℂ).re| := by simp
          _ ≤ ‖(⟨1, t⟩ : ℂ)‖ := Complex.abs_re_le_norm _
      · calc ‖(⟨1, t⟩ : ℂ)‖ ≤ |(⟨1, t⟩ : ℂ).re| + |(⟨1, t⟩ : ℂ).im| := Complex.norm_le_abs_re_add_abs_im _
          _ = 1 + |t| := by simp
          _ ≤ 4 + 2 * |t| := by linarith [abs_nonneg t]
    have hclog : ‖Complex.log ((⟨2, t⟩ : ℂ) - 1)‖ ≤ Real.log (4 + 2 * |t|) + Real.pi := by
      calc ‖Complex.log ((⟨2, t⟩ : ℂ) - 1)‖
          ≤ |Real.log ‖(⟨2, t⟩ : ℂ) - 1‖| + |((⟨2, t⟩ : ℂ) - 1).arg| := by
            simpa [Complex.log_re, Complex.log_im] using Complex.norm_le_abs_re_add_abs_im (Complex.log ((⟨2, t⟩ : ℂ) - 1))
        _ ≤ Real.log (4 + 2 * |t|) + Real.pi := by
            have h1 : |Real.log ‖(⟨2, t⟩ : ℂ) - 1‖| = Real.log ‖(⟨2, t⟩ : ℂ) - 1‖ :=
              abs_of_nonneg (Real.log_nonneg hnorm_sub.1)
            rw [h1]
            exact add_le_add (Real.log_le_log (by linarith [hnorm_sub.1]) hnorm_sub.2)
              (Complex.abs_arg_le_pi _)
    calc ‖Complex.log ((⟨2, t⟩ : ℂ) - 1) + primeLogSum (⟨2, t⟩ : ℂ)‖
        ≤ ‖Complex.log ((⟨2, t⟩ : ℂ) - 1)‖ + ‖primeLogSum (⟨2, t⟩ : ℂ)‖ := norm_add_le _ _
      _ ≤ (Real.log (4 + 2 * |t|) + Real.pi) + 4 := add_le_add hclog hpl
      _ ≤ 10 * Real.log (4 + 2 * |t|) := by linarith [Real.pi_lt_four]

  have hint_bd : ‖∫ u in σ..2, logDeriv regZeta (⟨u, t⟩ : ℂ)‖ ≤ 7 * C₀ * Real.log (4 + 2 * |t|) := by
    have hpt : ∀ u ∈ Set.Ioc σ 2, ‖logDeriv regZeta (⟨u, t⟩ : ℂ)‖ ≤ 5 * C₀ * Real.log (4 + 2 * |t|) := by
      intro u hu
      have hdist : ∀ ρ : ℂ, 0 < ρ.re → Goldbach.regularizedL (1 : DirichletCharacter ℂ 1) ρ = 0 →
          (1 / 4 : ℝ) ≤ ‖(⟨u, t⟩ : ℂ) - ρ‖ := by
        intro ρ hρ0 hρz
        have hρhalf := Goldbach.regularizedL_zero_line (1 : DirichletCharacter ℂ 1) grh_from_main hρ0 hρz
        have hre : 1 / 4 ≤ ((⟨u, t⟩ : ℂ) - ρ).re := by simp; linarith [hu.1, hρhalf]
        exact hre.trans (Complex.re_le_norm _)
      have hb := hld 1 1 t u (1 / 4) (by linarith [hu.1]) hu.2 (by norm_num) hdist
      have heq : 2 * ((1 : ℕ) : ℝ) * (2 + |t|) = 4 + 2 * |t| := by push_cast; ring
      rw [heq] at hb
      norm_num at hb
      change ‖logDeriv regZeta (⟨u, t⟩ : ℂ)‖ ≤ _ at hb
      linarith
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 5 * C₀ * Real.log (4 + 2 * |t|))
      (fun u hu => by rw [Set.uIoc_of_le hσ2] at hu; exact hpt u hu)
    have hlen : |2 - σ| ≤ 5 / 4 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hnn : 0 ≤ 5 * C₀ * Real.log (4 + 2 * |t|) := by positivity
    calc ‖∫ u in σ..2, logDeriv regZeta (⟨u, t⟩ : ℂ)‖
        ≤ 5 * C₀ * Real.log (4 + 2 * |t|) * |2 - σ| := h1
      _ ≤ 5 * C₀ * Real.log (4 + 2 * |t|) * (5 / 4) := mul_le_mul_of_nonneg_left hlen hnn
      _ ≤ 7 * C₀ * Real.log (4 + 2 * |t|) := by nlinarith [hC₀_pos, hlog_ge1]
  have heq : logRegZeta (⟨σ, t⟩ : ℂ) = logRegZeta (⟨2, t⟩ : ℂ) - ∫ u in σ..2, logDeriv regZeta (⟨u, t⟩ : ℂ) := by
    linear_combination -hftc
  rw [heq]
  calc ‖logRegZeta (⟨2, t⟩ : ℂ) - ∫ u in σ..2, logDeriv regZeta (⟨u, t⟩ : ℂ)‖
      ≤ ‖logRegZeta (⟨2, t⟩ : ℂ)‖ + ‖∫ u in σ..2, logDeriv regZeta (⟨u, t⟩ : ℂ)‖ := norm_sub_le _ _
    _ ≤ 10 * Real.log (4 + 2 * |t|) + 7 * C₀ * Real.log (4 + 2 * |t|) := add_le_add h2_bd hint_bd
    _ = (7 * C₀ + 10) * Real.log (4 + 2 * |t|) := by ring
    _ ≤ max 1 (10 * C₀ + 20) * Real.log (4 + 2 * |t|) :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_right _ _)) (by linarith)

theorem norm_logRegZeta_near_one :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, ‖s - 1‖ ≤ 1 / 4 → ‖logRegZeta s‖ ≤ C * ‖s - 1‖ := by
  obtain ⟨C₀, hC₀_pos, hld⟩ := Goldbach.norm_logDeriv_regularizedL_le
  refine ⟨max 1 (10 * C₀ * Real.log 5), le_max_left _ _, fun s hs => ?_⟩
  unfold logRegZeta
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(s - 1) * logDeriv regZeta (1 + (t : ℂ) * (s - 1))‖ ≤ (10 * C₀ * Real.log 5) * ‖s - 1‖ := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    set w : ℂ := 1 + (t : ℂ) * (s - 1)
    have hw1 : ‖w - 1‖ ≤ 1 / 4 := by
      have : w - 1 = (t : ℂ) * (s - 1) := by dsimp only [w]; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      nlinarith [ht.2, norm_nonneg (s - 1)]
    have hw_re : 3 / 4 ≤ w.re ∧ w.re ≤ 5 / 4 := by
      have h1 : |w.re - 1| ≤ 1 / 4 := by
        calc |w.re - 1| = |(w - 1).re| := by simp
          _ ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
          _ ≤ 1 / 4 := hw1
      exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
    have hw_im : |w.im| ≤ 1 / 4 := by
      calc |w.im| = |(w - 1).im| := by simp
        _ ≤ ‖w - 1‖ := Complex.abs_im_le_norm _
        _ ≤ 1 / 4 := hw1
    have hdist : ∀ ρ : ℂ, 0 < ρ.re → Goldbach.regularizedL (1 : DirichletCharacter ℂ 1) ρ = 0 →
        (1 / 4 : ℝ) ≤ ‖(⟨w.re, w.im⟩ : ℂ) - ρ‖ := by
      intro ρ hρ0 hρz
      have hρhalf := Goldbach.regularizedL_zero_line (1 : DirichletCharacter ℂ 1) grh_from_main hρ0 hρz
      have hre : 1 / 4 ≤ ((⟨w.re, w.im⟩ : ℂ) - ρ).re := by simp; linarith [hw_re.1, hρhalf]
      exact hre.trans (Complex.re_le_norm _)
    have hb := hld 1 1 w.im w.re (1 / 4) (by linarith [hw_re.1]) (by linarith [hw_re.2]) (by norm_num) hdist
    have hlog5 : Real.log (2 * ((1 : ℕ) : ℝ) * (2 + |w.im|)) ≤ Real.log 5 :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    have h5 : ‖logDeriv regZeta w‖ ≤ 5 * C₀ * Real.log 5 := by
      have hweq : (⟨w.re, w.im⟩ : ℂ) = w := Complex.eta w
      rw [hweq] at hb
      norm_num at hb
      change ‖logDeriv regZeta w‖ ≤ _ at hb
      have hlog5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
      have hle_mul : C₀ * Real.log (2 * (2 + |w.im|)) * 5 ≤ 5 * C₀ * Real.log 5 := by
        have h2 : Real.log (2 * (2 + |w.im|)) ≤ Real.log 5 := by simpa using hlog5
        nlinarith [hC₀_pos, h2]
      exact hb.trans hle_mul
    rw [norm_mul]
    have hlog5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    have hC_nn : 0 ≤ C₀ * Real.log 5 := mul_nonneg hC₀_pos.le hlog5_nn
    calc ‖s - 1‖ * ‖logDeriv regZeta w‖
        ≤ ‖s - 1‖ * (5 * C₀ * Real.log 5) := mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
      _ ≤ (10 * C₀ * Real.log 5) * ‖s - 1‖ := by nlinarith [hC_nn, norm_nonneg (s - 1)]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simp only [sub_zero, abs_one, mul_one] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

def zetaPow (ξ s : ℂ) : ℂ :=
  Complex.exp (ξ * (logRegZeta s - Complex.log (s - 1)))

lemma differentiableOn_zetaPow (ξ : ℂ) :
    DifferentiableOn ℂ (zetaPow ξ) ({s : ℂ | 1 / 2 < s.re} ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane}) := by
  intro s hs
  have h1 : DifferentiableAt ℂ logRegZeta s := (hasDerivAt_logRegZeta hs.1).differentiableAt
  have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.log (z - 1)) s := by
    have h := ((Complex.hasDerivAt_log hs.2).comp s ((hasDerivAt_id s).sub_const 1)).differentiableAt
    simpa only [Function.comp_def, id_eq] using h
  exact ((h1.sub h2).const_mul ξ).cexp.differentiableWithinAt

lemma zetaPow_eq_exp_primeLogSum (ξ : ℂ) {s : ℂ} (hs : 1 < s.re) :
    zetaPow ξ s = Complex.exp (ξ * primeLogSum s) := by
  unfold zetaPow
  rw [logRegZeta_eq_log_add_primeLogSum hs]
  ring_nf

end
end KcOmegaSD

end
