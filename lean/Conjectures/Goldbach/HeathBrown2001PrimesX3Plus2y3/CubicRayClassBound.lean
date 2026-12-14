import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassCount

/-!
# Ray-Class and Grossencharacter Partial-Sum Bounds in Z[2^(1/3)]

Proves the shifted-congruence Riemann-sum asymptotic for `omegaGrossen μ k` over
`fundDomainFinset X`, yielding:
1. `card_fundDomainFinset_congr`: ray-class lattice-point count in `fundDomainFinset X`
   with `O(X^(2/3))` error.
2. `sum_rayGrossenchar_bound`: `‖∑_{z ∈ fundDomainFinset X} rayGrossenchar χ j k z‖ ≤ C * X^(2/3)`
   for every nontrivial `(χ, j, k) ≠ (trivial M, 0, 0)`.
3. `sum_rayGrossenchar_trivial_main`: main term `(φ_K(M) / M^3) * γ₀ * X + O(X^(2/3))`
   for `(trivial M, 0, 0)`.
-/

namespace HeathBrown2001

open MeasureTheory Set Filter Topology BigOperators
open scoped Classical

/-! ## Section 1: Homogeneity and Scale Invariance -/

lemma omegaGrossen_smul {lam : ℝ} (hlam : 0 < lam) (μ : ℝ) (k : ℤ) (q : ℝ × ℂ) :
    omegaGrossen μ k (lam • q) = omegaGrossen μ k q := by
  unfold omegaGrossen
  have h1 : (lam • q).1 = lam * q.1 := rfl
  have h2 : (lam • q).2 = (lam : ℂ) * q.2 := by
    change lam • q.2 = (lam : ℂ) * q.2
    rw [Complex.real_smul]
  rw [h1, h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  have hlamC : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  have hdiv : (lam : ℂ) * q.2 / ((lam * ‖q.2‖ : ℝ) : ℂ) = q.2 / (‖q.2‖ : ℂ) := by
    rw [Complex.ofReal_mul, mul_div_mul_left _ _ hlamC]
  have hrat : (lam * q.1) ^ 2 / (lam * ‖q.2‖) ^ 2 = q.1 ^ 2 / ‖q.2‖ ^ 2 := by
    rw [mul_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hlam.ne')]
  rw [hdiv, hrat]

lemma mem_omegaSet_smul {lam R : ℝ} (hlam : 0 < lam) (q : ℝ × ℂ) :
    (lam • q) ∈ omegaSet (lam * R) ↔ q ∈ omegaSet R := by
  have h1 : (lam • q).1 = lam * q.1 := rfl
  have h2 : ‖(lam • q).2‖ = lam * ‖q.2‖ := by
    change ‖lam • q.2‖ = lam * ‖q.2‖
    rw [norm_smul, Real.norm_of_nonneg hlam.le]
  simp only [omegaSet, mem_ofPred_eq, h1, h2]
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have hlam3 : 0 < lam ^ 3 := pow_pos hlam 3
  constructor
  · rintro ⟨ha, hb, hc, hd⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact pos_of_mul_pos_right ha hlam.le
    · rw [mul_pow, mul_pow] at hb
      exact le_of_mul_le_mul_left hb hlam2
    · rw [mul_pow, mul_pow] at hc
      have hc' : lam ^ 2 * q.1 ^ 2 < lam ^ 2 * (eps0 ^ 3 * ‖q.2‖ ^ 2) := by linarith
      exact lt_of_mul_lt_mul_left hc' hlam2.le
    · rw [mul_pow, mul_pow] at hd
      have hd' : lam ^ 3 * (q.1 * ‖q.2‖ ^ 2) ≤ lam ^ 3 * R ^ 3 := by linarith
      exact le_of_mul_le_mul_left hd' hlam3
  · rintro ⟨ha, hb, hc, hd⟩
    refine ⟨mul_pos hlam ha, ?_, ?_, ?_⟩
    · rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left hb hlam2.le
    · rw [mul_pow, mul_pow]
      have : lam ^ 2 * q.1 ^ 2 < lam ^ 2 * (eps0 ^ 3 * ‖q.2‖ ^ 2) :=
        mul_lt_mul_of_pos_left hc hlam2
      linarith
    · rw [mul_pow, mul_pow]
      have : lam ^ 3 * (q.1 * ‖q.2‖ ^ 2) ≤ lam ^ 3 * R ^ 3 :=
        mul_le_mul_of_nonneg_left hd hlam3.le
      linarith

lemma toRC_add (x y : CubicInt) : toRC (x + y) = toRC x + toRC y := by
  apply Prod.ext
  · simp [toRC, CubicInt.add_a]
  · apply Complex.ext <;> simp [toRC, CubicInt.add_b, CubicInt.add_c]

lemma toRC_ofNat_mul (M : ℕ) (w : CubicInt) :
    toRC (CubicInt.ofInt (M : ℤ) * w) = (M : ℝ) • toRC w := by
  apply Prod.ext
  · simp [toRC, CubicInt.ofInt, CubicInt.mul_a]
  · apply Complex.ext <;> simp [toRC, CubicInt.ofInt, CubicInt.mul_b, CubicInt.mul_c, Complex.real_smul]

/-! ## Section 2: Shell Inclusion for Arbitrary Close Point Pairs -/

/-- Generalization of `mem_weberShellSet_of_disagree` to any pair `(q, q0)` with
    `|q.1 - q0.1| ≤ 4` and `‖q.2 - q0.2‖ ≤ 6`. -/
lemma mem_weberShellSet_of_dist {R : ℝ} (hR : 20 ≤ R) {q q0 : ℝ × ℂ}
    (hr_dist : |q.1 - q0.1| ≤ 4) (hw_dist : ‖q.2 - q0.2‖ ≤ 6)
    (hdis : (q ∈ omegaSet R) ↔ ¬ (q0 ∈ omegaSet R)) :
    q ∈ weberShellSet R := by
  have hnorm_dist : |‖q.2‖ - ‖q0.2‖| ≤ 6 :=
    (abs_norm_sub_norm_le q.2 q0.2).trans hw_dist
  have hR0 : 0 < R := by linarith
  have hin_bnd : ∀ x : ℝ × ℂ, x ∈ omegaSet R → 0 < x.1 ∧ x.1 ≤ eps0 * R ∧ ‖x.2‖ ≤ R := by
    intro x ⟨hx1, hx2, hx3, hx4⟩
    refine ⟨hx1, ?_, ?_⟩
    · have hcube : x.1 ^ 3 ≤ (eps0 * R) ^ 3 := by
        have h1 : x.1 ^ 3 < eps0 ^ 3 * (x.1 * ‖x.2‖ ^ 2) := by
          have := mul_lt_mul_of_pos_left hx3 hx1; linarith
        have h2 : eps0 ^ 3 * (x.1 * ‖x.2‖ ^ 2) ≤ (eps0 * R) ^ 3 := by
          have : (eps0 * R) ^ 3 = eps0 ^ 3 * R ^ 3 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hx4 (pow_pos eps0_pos 3).le
        linarith
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt (mul_nonneg eps0_pos.le hR0.le) (by norm_num : 3 ≠ 0)
      linarith
    · have hcube : ‖x.2‖ ^ 3 ≤ R ^ 3 := by
        have hle : ‖x.2‖ ≤ x.1 := by nlinarith [norm_nonneg x.2, hx1]
        have : ‖x.2‖ ^ 3 ≤ x.1 * ‖x.2‖ ^ 2 := by nlinarith [sq_nonneg ‖x.2‖]
        linarith
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt hR0.le (by norm_num : 3 ≠ 0)
      linarith
  have hq_in_or_q0_in : q ∈ omegaSet R ∨ q0 ∈ omegaSet R := by
    by_cases h : q ∈ omegaSet R
    · exact Or.inl h
    · exact Or.inr (by by_contra h0; exact h (hdis.mpr h0))
  have hq_le_5R : |q.1| ≤ 5 * R ∧ |q0.1| ≤ 5 * R ∧ ‖q.2‖ ≤ 2 * R ∧ ‖q0.2‖ ≤ 2 * R := by
    rcases hq_in_or_q0_in with hq | hq0
    · have ⟨h1, h2, h3⟩ := hin_bnd q hq
      have h4 := abs_le.mp hr_dist
      have h5 := abs_le.mp hnorm_dist
      refine ⟨by rw [abs_of_pos h1]; nlinarith [eps0_lt],
        by rw [abs_le]; constructor <;> nlinarith [eps0_lt],
        by linarith, by linarith⟩
    · have ⟨h1, h2, h3⟩ := hin_bnd q0 hq0
      have h4 := abs_le.mp hr_dist
      have h5 := abs_le.mp hnorm_dist
      refine ⟨by rw [abs_le]; constructor <;> nlinarith [eps0_lt],
        by rw [abs_of_pos h1]; nlinarith [eps0_lt],
        by linarith, by linarith⟩
  by_cases hsign : q.1 ≤ 0 ∨ q0.1 ≤ 0
  · apply Or.inl; apply Or.inl; apply Or.inl
    have h4 := abs_le.mp hr_dist
    have h5 := abs_le.mp hnorm_dist
    rcases hq_in_or_q0_in with hq | hq0
    · have hq0_le : q0.1 ≤ 0 := by rcases hsign with h | h; linarith [hq.1]; exact h
      have hq1_le : q.1 ≤ 4 := by linarith
      have hw_le : ‖q.2‖ ≤ 4 := by nlinarith [hq.2.1, hq.1, norm_nonneg q.2]
      exact ⟨by rw [abs_le]; constructor <;> linarith [hq.1], by linarith⟩
    · have hq_le : q.1 ≤ 0 := by rcases hsign with h | h; exact h; linarith [hq0.1]
      have hq01_le : q0.1 ≤ 4 := by linarith
      have hw0_le : ‖q0.2‖ ≤ 4 := by nlinarith [hq0.2.1, hq0.1, norm_nonneg q0.2]
      exact ⟨by rw [abs_le]; constructor <;> linarith [hq0.1], by linarith⟩
  push Not at hsign
  have hq1_pos : 0 < q.1 := hsign.1
  have hq01_pos : 0 < q0.1 := hsign.2
  have hq1_le : q.1 ≤ 5 * R := by linarith [(abs_le.mp hq_le_5R.1).2]
  have hdiff_w2 : |‖q.2‖ ^ 2 - ‖q0.2‖ ^ 2| ≤ 24 * R := by
    have hfac : ‖q.2‖ ^ 2 - ‖q0.2‖ ^ 2 = (‖q.2‖ - ‖q0.2‖) * (‖q.2‖ + ‖q0.2‖) := by ring
    rw [hfac, abs_mul]
    have hsum : |‖q.2‖ + ‖q0.2‖| ≤ 4 * R := by
      rw [abs_of_nonneg (by positivity)]; linarith [hq_le_5R.2.2.1, hq_le_5R.2.2.2]
    nlinarith [abs_nonneg (‖q.2‖ - ‖q0.2‖)]
  have hdiff_r2 : |q.1 ^ 2 - q0.1 ^ 2| ≤ 40 * R := by
    have hfac : q.1 ^ 2 - q0.1 ^ 2 = (q.1 - q0.1) * (q.1 + q0.1) := by ring
    rw [hfac, abs_mul]
    have hsum : |q.1 + q0.1| ≤ 10 * R := by
      rw [abs_of_pos (by linarith)]; linarith [(abs_le.mp hq_le_5R.1).2, (abs_le.mp hq_le_5R.2.1).2]
    nlinarith [abs_nonneg (q.1 - q0.1)]
  by_cases hc2 : (‖q.2‖ ^ 2 ≤ q.1 ^ 2) ↔ (‖q0.2‖ ^ 2 ≤ q0.1 ^ 2)
  · by_cases hc3 : (q.1 ^ 2 < eps0 ^ 3 * ‖q.2‖ ^ 2) ↔ (q0.1 ^ 2 < eps0 ^ 3 * ‖q0.2‖ ^ 2)
    · apply Or.inr
      have hc4 : ¬ ((q.1 * ‖q.2‖ ^ 2 ≤ R ^ 3) ↔ (q0.1 * ‖q0.2‖ ^ 2 ≤ R ^ 3)) := by
        intro h4
        have heqv : q ∈ omegaSet R ↔ q0 ∈ omegaSet R := by
          simp only [omegaSet, mem_ofPred_eq, hq1_pos, hq01_pos, true_and]
          exact and_congr hc2 (and_congr hc3 h4)
        by_cases hq : q ∈ omegaSet R
        · exact hdis.mp hq (heqv.mp hq)
        · exact hq (hdis.mpr (fun h0 => hq (heqv.mpr h0)))
      have hq1_ge : R / 2 ≤ q.1 := by
        by_contra hlt
        push Not at hlt
        have h4 := abs_le.mp hr_dist
        have h5 := abs_le.mp hnorm_dist
        have hq0_lt : q0.1 < R / 2 + 4 := by linarith
        have hboth_w : ‖q.2‖ ≤ R / 2 + 10 ∧ ‖q0.2‖ ≤ R / 2 + 10 := by
          rcases hq_in_or_q0_in with hq | hq0
          · have hw : ‖q.2‖ ≤ q.1 := by nlinarith [hq.2.1, hq.1, norm_nonneg q.2]
            exact ⟨by linarith, by linarith⟩
          · have hw0 : ‖q0.2‖ ≤ q0.1 := by nlinarith [hq0.2.1, hq0.1, norm_nonneg q0.2]
            exact ⟨by linarith, by linarith⟩
        have hq_prod : q.1 * ‖q.2‖ ^ 2 ≤ R ^ 3 := by
          have hw2 : ‖q.2‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg q.2]
          nlinarith [sq_nonneg ‖q.2‖]
        have hq0_prod : q0.1 * ‖q0.2‖ ^ 2 ≤ R ^ 3 := by
          have hw2 : ‖q0.2‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg q0.2]
          nlinarith [sq_nonneg ‖q0.2‖]
        exact hc4 ⟨fun _ => hq0_prod, fun _ => hq_prod⟩
      refine ⟨hq1_ge, hq1_le, ?_⟩
      have hdiff : |q.1 * ‖q.2‖ ^ 2 - q0.1 * ‖q0.2‖ ^ 2| ≤ 136 * R ^ 2 := by
        have hre : q.1 * ‖q.2‖ ^ 2 - q0.1 * ‖q0.2‖ ^ 2 =
            (q.1 - q0.1) * ‖q.2‖ ^ 2 + q0.1 * (‖q.2‖ ^ 2 - ‖q0.2‖ ^ 2) := by ring
        rw [hre]
        have htri := abs_add_le ((q.1 - q0.1) * ‖q.2‖ ^ 2) (q0.1 * (‖q.2‖ ^ 2 - ‖q0.2‖ ^ 2))
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖q.2‖)] at htri
        have h1 : |q.1 - q0.1| * ‖q.2‖ ^ 2 ≤ 4 * (4 * R ^ 2) := by
          have hw2 : ‖q.2‖ ^ 2 ≤ 4 * R ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg q.2) hq_le_5R.2.2.1 2; linarith
          exact mul_le_mul hr_dist hw2 (sq_nonneg ‖q.2‖) (by norm_num)
        have h2 : |q0.1| * |‖q.2‖ ^ 2 - ‖q0.2‖ ^ 2| ≤ (5 * R) * (24 * R) :=
          mul_le_mul hq_le_5R.2.1 hdiff_w2 (abs_nonneg _) (by linarith)
        linarith
      have h1 := abs_le.mp hdiff
      have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
      by_cases h : q.1 * ‖q.2‖ ^ 2 ≤ R ^ 3
      · have h0 : R ^ 3 < q0.1 * ‖q0.2‖ ^ 2 := by
          by_contra hle; push Not at hle; exact hc4 ⟨fun _ => hle, fun _ => h⟩
        rw [abs_le]; constructor <;> linarith
      · push Not at h
        have h0 : q0.1 * ‖q0.2‖ ^ 2 ≤ R ^ 3 := by
          by_contra hgt; exact hc4 ⟨fun hh => absurd hh h.not_ge, fun hh => absurd hh hgt⟩
        rw [abs_le]; constructor <;> linarith
    · apply Or.inl; apply Or.inr
      refine ⟨hq1_pos.le, hq1_le, ?_⟩
      have he3 : 0 < eps0 ^ 3 := pow_pos eps0_pos 3
      have hinv_nn : 0 ≤ eps0⁻¹ ^ 3 := pow_nonneg (inv_nonneg.mpr eps0_pos.le) 3
      have hinv_le : eps0⁻¹ ^ 3 ≤ 1 :=
        pow_le_one₀ (inv_nonneg.mpr eps0_pos.le) (inv_le_one_of_one_le₀ eps0_gt_one.le)
      have hdiff : |(‖q.2‖ ^ 2 - eps0⁻¹ ^ 3 * q.1 ^ 2) - (‖q0.2‖ ^ 2 - eps0⁻¹ ^ 3 * q0.1 ^ 2)| ≤
          64 * R := by
        have hre : (‖q.2‖ ^ 2 - eps0⁻¹ ^ 3 * q.1 ^ 2) - (‖q0.2‖ ^ 2 - eps0⁻¹ ^ 3 * q0.1 ^ 2) =
            (‖q.2‖ ^ 2 - ‖q0.2‖ ^ 2) - eps0⁻¹ ^ 3 * (q.1 ^ 2 - q0.1 ^ 2) := by ring
        rw [hre]
        have htri := abs_sub (‖q.2‖ ^ 2 - ‖q0.2‖ ^ 2) (eps0⁻¹ ^ 3 * (q.1 ^ 2 - q0.1 ^ 2))
        rw [abs_mul, abs_of_nonneg hinv_nn] at htri
        have hmul : eps0⁻¹ ^ 3 * |q.1 ^ 2 - q0.1 ^ 2| ≤ 1 * (40 * R) :=
          mul_le_mul hinv_le hdiff_r2 (abs_nonneg _) zero_le_one
        linarith
      have h1 := abs_le.mp hdiff
      by_cases h : q.1 ^ 2 < eps0 ^ 3 * ‖q.2‖ ^ 2
      · have h0 : eps0 ^ 3 * ‖q0.2‖ ^ 2 ≤ q0.1 ^ 2 := by
          by_contra hlt; push Not at hlt; exact hc3 ⟨fun _ => hlt, fun _ => h⟩
        have ha : eps0⁻¹ ^ 3 * q.1 ^ 2 < ‖q.2‖ ^ 2 := by
          rw [inv_pow, inv_mul_lt_iff₀ he3]; exact h
        have hb : ‖q0.2‖ ^ 2 ≤ eps0⁻¹ ^ 3 * q0.1 ^ 2 := by
          rw [inv_pow, le_inv_mul_iff₀ he3]; exact h0
        rw [abs_le]; constructor <;> linarith
      · push Not at h
        have h0 : q0.1 ^ 2 < eps0 ^ 3 * ‖q0.2‖ ^ 2 := by
          by_contra hle; exact hc3 ⟨fun hh => absurd hh h.not_gt, fun hh => absurd hh hle⟩
        have ha : ‖q.2‖ ^ 2 ≤ eps0⁻¹ ^ 3 * q.1 ^ 2 := by
          rw [inv_pow, le_inv_mul_iff₀ he3]; exact h
        have hb : eps0⁻¹ ^ 3 * q0.1 ^ 2 < ‖q0.2‖ ^ 2 := by
          rw [inv_pow, inv_mul_lt_iff₀ he3]; exact h0
        rw [abs_le]; constructor <;> linarith
  · apply Or.inl; apply Or.inl; apply Or.inr
    refine ⟨hq1_pos.le, hq1_le, ?_⟩
    have hdiff : |(‖q.2‖ ^ 2 - q.1 ^ 2) - (‖q0.2‖ ^ 2 - q0.1 ^ 2)| ≤ 64 * R := by
      have hre : (‖q.2‖ ^ 2 - q.1 ^ 2) - (‖q0.2‖ ^ 2 - q0.1 ^ 2) =
          (‖q.2‖ ^ 2 - ‖q0.2‖ ^ 2) - (q.1 ^ 2 - q0.1 ^ 2) := by ring
      rw [hre]
      linarith [abs_sub (‖q.2‖ ^ 2 - ‖q0.2‖ ^ 2) (q.1 ^ 2 - q0.1 ^ 2)]
    have h1 := abs_le.mp hdiff
    by_cases h : ‖q.2‖ ^ 2 ≤ q.1 ^ 2
    · have h0 : q0.1 ^ 2 < ‖q0.2‖ ^ 2 := by
        by_contra hle; push Not at hle; exact hc2 ⟨fun _ => hle, fun _ => h⟩
      rw [abs_le]; constructor <;> linarith
    · push Not at h
      have h0 : ‖q0.2‖ ^ 2 ≤ q0.1 ^ 2 := by
        by_contra hgt; exact hc2 ⟨fun hh => absurd hh h.not_ge, fun hh => absurd hh hgt⟩
      rw [abs_le]; constructor <;> linarith

/-! ## Section 3: Oscillation Bound for `omegaGrossen` and `1/r` Integral -/

private lemma norm_zpow_sub_le {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (k : ℤ) :
    ‖u ^ k - v ^ k‖ ≤ (|k| : ℝ) * ‖u - v‖ := by
  have hnat : ∀ (a b : ℂ), ‖a‖ = 1 → ‖b‖ = 1 → ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * ‖a - b‖ := by
    intro a b ha hb n
    induction n with
    | zero => simp
    | succ n ih =>
      have hid : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
      rw [hid]
      calc ‖a * (a ^ n - b ^ n) + (a - b) * b ^ n‖
          ≤ ‖a * (a ^ n - b ^ n)‖ + ‖(a - b) * b ^ n‖ := norm_add_le _ _
        _ = ‖a ^ n - b ^ n‖ + ‖a - b‖ := by
              rw [norm_mul, norm_mul, ha, one_mul, norm_pow, hb, one_pow, mul_one]
        _ ≤ (n : ℝ) * ‖a - b‖ + ‖a - b‖ := by linarith
        _ = ((n + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring
  cases k with
  | ofNat n =>
    simpa using hnat u v hu hv n
  | negSucc n =>
    have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
    have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hv]; norm_num)
    have hinv : ‖u⁻¹ - v⁻¹‖ = ‖u - v‖ := by
      have hid : u⁻¹ - v⁻¹ = -(u - v) * u⁻¹ * v⁻¹ := by field_simp [hu0, hv0]; ring
      rw [hid, norm_mul, norm_mul, norm_neg, norm_inv, norm_inv, hu, hv, inv_one, mul_one, mul_one]
    have h1 := hnat u⁻¹ v⁻¹ (by rw [norm_inv, hu, inv_one]) (by rw [norm_inv, hv, inv_one]) (n + 1)
    rw [hinv] at h1
    have habs : |(Int.negSucc n : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
      rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity)]
    rw [habs]
    simpa [zpow_negSucc, inv_pow] using h1

private lemma norm_exp_I_mul_sub_le (t₁ t₂ : ℝ) :
    ‖Complex.exp (Complex.I * (t₁ : ℂ)) - Complex.exp (Complex.I * (t₂ : ℂ))‖ ≤ |t₁ - t₂| := by
  have hderiv : ∀ s ∈ uIcc t₂ t₁,
      HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
        (Complex.exp (Complex.I * (s : ℂ)) * (Complex.I * (1 : ℂ))) s :=
      ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I).cexp
    convert h1 using 1
    ring
  have hint : IntervalIntegrable (fun s : ℝ => Complex.I * Complex.exp (Complex.I * (s : ℂ))) volume t₂ t₁ :=
    (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [← hftc]
  have hbound : ∀ s ∈ uIoc t₂ t₁, ‖Complex.I * Complex.exp (Complex.I * (s : ℂ))‖ ≤ 1 := by
    intro s _
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa [one_mul, abs_sub_comm] using hle

private lemma abs_log_sub_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ |a - b| / min a b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ha hab)),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub, ← Real.log_div hb.ne' ha.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    have h2 : b / a - 1 = (b - a) / a := by field_simp [ha.ne']
    linarith
  · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb hba)),
      abs_of_nonneg (sub_nonneg.mpr hba), ← Real.log_div ha.ne' hb.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    have h2 : a / b - 1 = (a - b) / b := by field_simp [hb.ne']
    linarith

/-- Explicit Lipschitz constant for `omegaGrossen μ k` on `omegaSet`. -/
noncomputable def omegaGrossenLip (μ : ℝ) (k : ℤ) : ℝ :=
  96 * (|k| : ℝ) + 208 * |(2 * Real.pi * μ - (k : ℝ) * phi0) / (3 * Real.log eps0)| + 1

lemma omegaGrossenLip_pos (μ : ℝ) (k : ℤ) : 0 < omegaGrossenLip μ k := by
  unfold omegaGrossenLip; positivity

lemma norm_omegaGrossen_sub_le_explicit (μ : ℝ) (k : ℤ) :
    ∀ {R : ℝ} {q q0 : ℝ × ℂ}, q ∈ omegaSet R → 96 < q.1 →
      |q.1 - q0.1| ≤ 4 → ‖q.2 - q0.2‖ ≤ 6 →
      ‖omegaGrossen μ k q - omegaGrossen μ k q0‖ ≤ omegaGrossenLip μ k / q.1 := by
  set α : ℝ := (2 * Real.pi * μ - (k : ℝ) * phi0) / (3 * Real.log eps0)
  change ∀ {R : ℝ} {q q0 : ℝ × ℂ}, q ∈ omegaSet R → 96 < q.1 →
    |q.1 - q0.1| ≤ 4 → ‖q.2 - q0.2‖ ≤ 6 →
    ‖omegaGrossen μ k q - omegaGrossen μ k q0‖ ≤ (96 * (|k| : ℝ) + 208 * |α| + 1) / q.1
  intro R q q0 hq hq96 hr_dist hw_dist
  have hq1_pos : 0 < q.1 := by linarith
  have hq01_gt : q.1 / 2 < q0.1 := by linarith [(abs_le.mp hr_dist).2]
  have hq01_pos : 0 < q0.1 := by linarith
  have hw_gt : q.1 / 8 < ‖q.2‖ := by
    have heps3 : eps0 ^ 3 < 64 := by
      have : eps0 < 4 := by linarith [eps0_lt]
      nlinarith [eps0_pos, sq_nonneg eps0]
    have hlt : q.1 ^ 2 < 64 * ‖q.2‖ ^ 2 := by nlinarith [hq.2.2.1, sq_nonneg ‖q.2‖]
    nlinarith [norm_nonneg q.2]
  have hw_pos : 0 < ‖q.2‖ := by linarith
  have hw0_gt : q.1 / 16 < ‖q0.2‖ := by
    have hnd := (abs_le.mp ((abs_norm_sub_norm_le q.2 q0.2).trans hw_dist)).2
    linarith
  have hw0_pos : 0 < ‖q0.2‖ := by linarith
  set u : ℂ := q.2 / (‖q.2‖ : ℂ)
  set v : ℂ := q0.2 / (‖q0.2‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    unfold u; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hw_pos.ne']
  have hv_norm : ‖v‖ = 1 := by
    unfold v; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hw0_pos.ne']
  have huv_dist : ‖u - v‖ ≤ 96 / q.1 := by
    have hid : u - v = (q.2 - q0.2) / (‖q.2‖ : ℂ) + q0.2 * ((‖q0.2‖ - ‖q.2‖ : ℝ) : ℂ) / ((‖q.2‖ : ℂ) * (‖q0.2‖ : ℂ)) := by
      unfold u v
      have h1 : (‖q.2‖ : ℂ) ≠ 0 := by exact_mod_cast hw_pos.ne'
      have h2 : (‖q0.2‖ : ℂ) ≠ 0 := by exact_mod_cast hw0_pos.ne'
      push_cast; field_simp [h1, h2]; ring
    rw [hid]
    calc ‖(q.2 - q0.2) / (‖q.2‖ : ℂ) + q0.2 * ((‖q0.2‖ - ‖q.2‖ : ℝ) : ℂ) / ((‖q.2‖ : ℂ) * (‖q0.2‖ : ℂ))‖
        ≤ ‖(q.2 - q0.2) / (‖q.2‖ : ℂ)‖ + ‖q0.2 * ((‖q0.2‖ - ‖q.2‖ : ℝ) : ℂ) / ((‖q.2‖ : ℂ) * (‖q0.2‖ : ℂ))‖ :=
          norm_add_le _ _
      _ = ‖q.2 - q0.2‖ / ‖q.2‖ + |‖q0.2‖ - ‖q.2‖| / ‖q.2‖ := by
          rw [norm_div, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Complex.norm_real, Real.norm_of_nonneg hw_pos.le, Real.norm_of_nonneg hw0_pos.le, Real.norm_eq_abs]
          congr 1; field_simp [hw_pos.ne', hw0_pos.ne']
      _ ≤ 6 / ‖q.2‖ + 6 / ‖q.2‖ := by
          have hnd : |‖q0.2‖ - ‖q.2‖| ≤ 6 := by
            rw [abs_sub_comm]; exact (abs_norm_sub_norm_le q.2 q0.2).trans hw_dist
          gcongr
      _ = 12 / ‖q.2‖ := by ring
      _ ≤ 12 / (q.1 / 8) := by gcongr
      _ = 96 / q.1 := by ring
  set t1 : ℝ := α * Real.log (q.1 ^ 2 / ‖q.2‖ ^ 2)
  set t2 : ℝ := α * Real.log (q0.1 ^ 2 / ‖q0.2‖ ^ 2)
  have ht_dist : |t1 - t2| ≤ (208 * |α|) / q.1 := by
    have hlog1 : Real.log (q.1 ^ 2 / ‖q.2‖ ^ 2) = 2 * Real.log q.1 - 2 * Real.log ‖q.2‖ := by
      rw [Real.log_div (pow_ne_zero 2 hq1_pos.ne') (pow_ne_zero 2 hw_pos.ne'), Real.log_pow, Real.log_pow]
      push_cast; ring
    have hlog2 : Real.log (q0.1 ^ 2 / ‖q0.2‖ ^ 2) = 2 * Real.log q0.1 - 2 * Real.log ‖q0.2‖ := by
      rw [Real.log_div (pow_ne_zero 2 hq01_pos.ne') (pow_ne_zero 2 hw0_pos.ne'), Real.log_pow, Real.log_pow]
      push_cast; ring
    have hlr : |Real.log q.1 - Real.log q0.1| ≤ 8 / q.1 := by
      have h1 := abs_log_sub_log_le hq1_pos hq01_pos
      have hmin : q.1 / 2 ≤ min q.1 q0.1 := le_min (by linarith) hq01_gt.le
      calc |Real.log q.1 - Real.log q0.1| ≤ |q.1 - q0.1| / min q.1 q0.1 := h1
        _ ≤ 4 / (q.1 / 2) := div_le_div₀ (by norm_num) hr_dist (by linarith) hmin
        _ = 8 / q.1 := by ring
    have hlw : |Real.log ‖q.2‖ - Real.log ‖q0.2‖| ≤ 96 / q.1 := by
      have h1 := abs_log_sub_log_le hw_pos hw0_pos
      have hmin : q.1 / 16 ≤ min ‖q.2‖ ‖q0.2‖ := le_min (by linarith) hw0_gt.le
      have hnd : |‖q.2‖ - ‖q0.2‖| ≤ 6 := (abs_norm_sub_norm_le q.2 q0.2).trans hw_dist
      calc |Real.log ‖q.2‖ - Real.log ‖q0.2‖| ≤ |‖q.2‖ - ‖q0.2‖| / min ‖q.2‖ ‖q0.2‖ := h1
        _ ≤ 6 / (q.1 / 16) := div_le_div₀ (by norm_num) hnd (by linarith) hmin
        _ = 96 / q.1 := by ring
    have hlog_diff : |Real.log (q.1 ^ 2 / ‖q.2‖ ^ 2) - Real.log (q0.1 ^ 2 / ‖q0.2‖ ^ 2)| ≤ 208 / q.1 := by
      rw [hlog1, hlog2]
      have hre : (2 * Real.log q.1 - 2 * Real.log ‖q.2‖) - (2 * Real.log q0.1 - 2 * Real.log ‖q0.2‖) =
          2 * (Real.log q.1 - Real.log q0.1) - 2 * (Real.log ‖q.2‖ - Real.log ‖q0.2‖) := by ring
      rw [hre]
      calc |2 * (Real.log q.1 - Real.log q0.1) - 2 * (Real.log ‖q.2‖ - Real.log ‖q0.2‖)|
          ≤ |2 * (Real.log q.1 - Real.log q0.1)| + |2 * (Real.log ‖q.2‖ - Real.log ‖q0.2‖)| := abs_sub _ _
        _ = 2 * |Real.log q.1 - Real.log q0.1| + 2 * |Real.log ‖q.2‖ - Real.log ‖q0.2‖| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * (8 / q.1) + 2 * (96 / q.1) := by linarith
        _ = 208 / q.1 := by ring
    unfold t1 t2
    rw [← mul_sub, abs_mul]
    calc |α| * |Real.log (q.1 ^ 2 / ‖q.2‖ ^ 2) - Real.log (q0.1 ^ 2 / ‖q0.2‖ ^ 2)|
        ≤ |α| * (208 / q.1) := mul_le_mul_of_nonneg_left hlog_diff (abs_nonneg _)
      _ = (208 * |α|) / q.1 := by ring
  have hrew1 : omegaGrossen μ k q = u ^ k * Complex.exp (Complex.I * (t1 : ℂ)) := by
    unfold omegaGrossen u t1 α
    rw [Complex.ofReal_mul, mul_assoc]
  have hrew2 : omegaGrossen μ k q0 = v ^ k * Complex.exp (Complex.I * (t2 : ℂ)) := by
    unfold omegaGrossen v t2 α
    rw [Complex.ofReal_mul, mul_assoc]
  rw [hrew1, hrew2]
  have hid : u ^ k * Complex.exp (Complex.I * (t1 : ℂ)) - v ^ k * Complex.exp (Complex.I * (t2 : ℂ)) =
      (u ^ k - v ^ k) * Complex.exp (Complex.I * (t1 : ℂ)) +
      v ^ k * (Complex.exp (Complex.I * (t1 : ℂ)) - Complex.exp (Complex.I * (t2 : ℂ))) := by ring
  rw [hid]
  have he1 : ‖Complex.exp (Complex.I * (t1 : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _
  have hvk : ‖v ^ k‖ = 1 := by rw [norm_zpow, hv_norm, one_zpow]
  calc ‖(u ^ k - v ^ k) * Complex.exp (Complex.I * (t1 : ℂ)) +
          v ^ k * (Complex.exp (Complex.I * (t1 : ℂ)) - Complex.exp (Complex.I * (t2 : ℂ)))‖
      ≤ ‖(u ^ k - v ^ k) * Complex.exp (Complex.I * (t1 : ℂ))‖ +
          ‖v ^ k * (Complex.exp (Complex.I * (t1 : ℂ)) - Complex.exp (Complex.I * (t2 : ℂ)))‖ :=
        norm_add_le _ _
    _ = ‖u ^ k - v ^ k‖ + ‖Complex.exp (Complex.I * (t1 : ℂ)) - Complex.exp (Complex.I * (t2 : ℂ))‖ := by
          rw [norm_mul, norm_mul, he1, mul_one, hvk, one_mul]
    _ ≤ (|k| : ℝ) * ‖u - v‖ + |t1 - t2| := by
          exact add_le_add (norm_zpow_sub_le hu_norm hv_norm k) (norm_exp_I_mul_sub_le t1 t2)
    _ ≤ (|k| : ℝ) * (96 / q.1) + (208 * |α|) / q.1 := by
          have : (0 : ℝ) ≤ (|k| : ℝ) := by positivity
          nlinarith
    _ ≤ (96 * (|k| : ℝ) + 208 * |α| + 1) / q.1 := by
          have h0 : (0 : ℝ) < 1 / q.1 := div_pos one_pos hq1_pos
          have hmul : (|k| : ℝ) * (96 / q.1) = 96 * (|k| : ℝ) / q.1 := by ring
          rw [add_div, add_div]; linarith

/-- Upper bound `∫_{omegaSet R} (p.1)⁻¹ ≤ (π / 2) * eps0^2 * R^2`. -/
lemma integral_inv_fst_omegaSet_le {R : ℝ} (hR : 0 < R) :
    ∫ p in omegaSet R, (p.1)⁻¹ ≤ (Real.pi / 2) * eps0 ^ 2 * R ^ 2 := by
  set S : Set (ℝ × ℂ) := {p : ℝ × ℂ | 0 < p.1 ∧ p.1 ≤ eps0 * R ∧ ‖p.2‖ ^ 2 ≤ p.1 ^ 2}
  have hsub : omegaSet R ⊆ S := by
    intro p hp
    refine ⟨hp.1, ?_, hp.2.1⟩
    have hcube : p.1 ^ 3 ≤ (eps0 * R) ^ 3 := by
      have h1 : p.1 ^ 3 < eps0 ^ 3 * (p.1 * ‖p.2‖ ^ 2) := by
        have := mul_lt_mul_of_pos_left hp.2.2.1 hp.1; linarith
      have h2 : eps0 ^ 3 * (p.1 * ‖p.2‖ ^ 2) ≤ (eps0 * R) ^ 3 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hp.2.2.2 (pow_pos eps0_pos 3).le
      linarith
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (mul_nonneg eps0_pos.le hR.le) (by norm_num : 3 ≠ 0)
    linarith
  have hmeas_S : MeasurableSet S := by
    have hSeq : S = {p : ℝ × ℂ | 0 < p.1} ∩ ({p : ℝ × ℂ | p.1 ≤ eps0 * R} ∩
        {p : ℝ × ℂ | ‖p.2‖ ^ 2 ≤ p.1 ^ 2}) := by
      ext p; simp [S]
    rw [hSeq]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le (continuous_norm.measurable.comp measurable_snd |>.pow_const 2)
          (measurable_fst.pow_const 2)))
  have hdisk_le : ∀ r : ℝ, volume {w : ℂ | ‖w‖ ^ 2 ≤ r ^ 2} ≤ ENNReal.ofReal (Real.pi * r ^ 2) := by
    intro r
    have h0 := volume_closed_annulus_le 0 (r ^ 2) (sq_nonneg r)
    simpa [sq_nonneg, sub_zero] using h0
  have hS_int : Integrable (S.indicator (fun p : ℝ × ℂ => (p.1)⁻¹)) volume := by
    rw [Measure.volume_eq_prod]
    refine integrable_prod_iff ?_ |>.mpr ⟨?_, ?_⟩
    · exact ((measurable_fst.inv).indicator hmeas_S).aestronglyMeasurable
    · filter_upwards with r
      by_cases hr : 0 < r ∧ r ≤ eps0 * R
      · have hslice : (fun w : ℂ => S.indicator (fun p : ℝ × ℂ => (p.1)⁻¹) (r, w)) =
            {w : ℂ | ‖w‖ ^ 2 ≤ r ^ 2}.indicator (fun _ => r⁻¹) := by
          ext w; by_cases hw : ‖w‖ ^ 2 ≤ r ^ 2 <;> simp [S, indicator, hr, hw]
        rw [hslice, integrable_indicator_iff (measurableSet_le (continuous_norm.measurable.pow_const 2) measurable_const)]
        have hfin : volume {w : ℂ | ‖w‖ ^ 2 ≤ r ^ 2} < ⊤ :=
          lt_of_le_of_lt (hdisk_le r) ENNReal.ofReal_lt_top
        exact integrableOn_const hfin.ne
      · have hslice : (fun w : ℂ => S.indicator (fun p : ℝ × ℂ => (p.1)⁻¹) (r, w)) = 0 := by
          ext w
          exact indicator_of_notMem (by intro h; exact hr ⟨h.1, h.2.1⟩) _
        rw [hslice]; exact integrable_zero _ _ _
    · have hnorm_le : ∀ r : ℝ,
          ∫ w : ℂ, ‖S.indicator (fun p : ℝ × ℂ => (p.1)⁻¹) (r, w)‖ ≤
          (Ioc 0 (eps0 * R)).indicator (fun r : ℝ => Real.pi * r) r := by
        intro r
        by_cases hr : 0 < r ∧ r ≤ eps0 * R
        · have hrm : r ∈ Ioc 0 (eps0 * R) := hr
          rw [indicator_of_mem hrm]
          have hslice : (fun w : ℂ => ‖S.indicator (fun p : ℝ × ℂ => (p.1)⁻¹) (r, w)‖) =
              {w : ℂ | ‖w‖ ^ 2 ≤ r ^ 2}.indicator (fun _ => r⁻¹) := by
            ext w; by_cases hw : ‖w‖ ^ 2 ≤ r ^ 2
            · simp [S, indicator, hr, hw, Real.norm_eq_abs, hr.1.le]
            · simp [S, indicator, hr, hw]
          rw [hslice, integral_indicator (measurableSet_le (continuous_norm.measurable.pow_const 2) measurable_const),
            setIntegral_const, smul_eq_mul, Measure.real_def]
          have hv : (volume {w : ℂ | ‖w‖ ^ 2 ≤ r ^ 2}).toReal ≤ Real.pi * r ^ 2 := by
            have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdisk_le r)
            rw [ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le (sq_nonneg r))] at h2
            exact h2
          calc (volume {w : ℂ | ‖w‖ ^ 2 ≤ r ^ 2}).toReal * r⁻¹
              ≤ (Real.pi * r ^ 2) * r⁻¹ := mul_le_mul_of_nonneg_right hv (inv_nonneg.mpr hr.1.le)
            _ = Real.pi * r := by field_simp [hr.1.ne']
        · have hrnm : r ∉ Ioc 0 (eps0 * R) := hr
          rw [indicator_of_notMem hrnm]
          have hslice : (fun w : ℂ => ‖S.indicator (fun p : ℝ × ℂ => (p.1)⁻¹) (r, w)‖) = fun _ => 0 := by
            ext w
            rw [indicator_of_notMem (by intro h; exact hr ⟨h.1, h.2.1⟩), norm_zero]
          rw [hslice, integral_zero]
      have hdom : Integrable ((Ioc 0 (eps0 * R)).indicator (fun r : ℝ => Real.pi * r)) volume := by
        rw [integrable_indicator_iff measurableSet_Ioc]
        exact (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      refine Integrable.mono' hdom ?_ ?_
      · exact (((measurable_fst.inv).indicator hmeas_S).norm.aestronglyMeasurable).integral_prod_right'
      · filter_upwards with r
        rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
        exact hnorm_le r
  have hS_on : IntegrableOn (fun p : ℝ × ℂ => (p.1)⁻¹) S volume :=
    (integrable_indicator_iff hmeas_S).mp hS_int
  have hle_S : ∫ p in omegaSet R, (p.1)⁻¹ ≤ ∫ p in S, (p.1)⁻¹ := by
    rw [← integral_indicator (measurableSet_omegaSet R), ← integral_indicator hmeas_S]
    refine integral_mono_of_nonneg ?_ hS_int ?_
    · filter_upwards with p
      by_cases hp : p ∈ omegaSet R
      · rw [indicator_of_mem hp]; exact inv_nonneg.mpr hp.1.le
      · rw [indicator_of_notMem hp]; exact le_refl 0
    · filter_upwards with p
      by_cases hp : p ∈ omegaSet R
      · rw [indicator_of_mem hp, indicator_of_mem (hsub hp)]
      · rw [indicator_of_notMem hp]
        by_cases hps : p ∈ S
        · rw [indicator_of_mem hps]; exact inv_nonneg.mpr hps.1.le
        · rw [indicator_of_notMem hps]
  have hS_eval : ∫ p in S, (p.1)⁻¹ ≤ (Real.pi / 2) * eps0 ^ 2 * R ^ 2 := by
    rw [← integral_indicator hmeas_S, Measure.volume_eq_prod, MeasureTheory.integral_prod _ hS_int]
    have hdom : Integrable ((Ioc 0 (eps0 * R)).indicator (fun r : ℝ => Real.pi * r)) volume := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hle_int : ∫ r : ℝ, (∫ w : ℂ, S.indicator (fun p : ℝ × ℂ => (p.1)⁻¹) (r, w)) ≤
        ∫ r : ℝ, (Ioc 0 (eps0 * R)).indicator (fun r : ℝ => Real.pi * r) r := by
      refine integral_mono hS_int.integral_prod_left hdom ?_
      intro r
      dsimp only
      by_cases hr : 0 < r ∧ r ≤ eps0 * R
      · have hrm : r ∈ Ioc 0 (eps0 * R) := hr
        rw [indicator_of_mem hrm]
        have hslice : (fun w : ℂ => S.indicator (fun p : ℝ × ℂ => (p.1)⁻¹) (r, w)) =
            {w : ℂ | ‖w‖ ^ 2 ≤ r ^ 2}.indicator (fun _ => r⁻¹) := by
          ext w; by_cases hw : ‖w‖ ^ 2 ≤ r ^ 2 <;> simp [S, indicator, hr, hw]
        rw [hslice, integral_indicator (measurableSet_le (continuous_norm.measurable.pow_const 2) measurable_const),
          setIntegral_const, smul_eq_mul, Measure.real_def]
        have hv : (volume {w : ℂ | ‖w‖ ^ 2 ≤ r ^ 2}).toReal ≤ Real.pi * r ^ 2 := by
          have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdisk_le r)
          rw [ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le (sq_nonneg r))] at h2
          exact h2
        calc (volume {w : ℂ | ‖w‖ ^ 2 ≤ r ^ 2}).toReal * r⁻¹
            ≤ (Real.pi * r ^ 2) * r⁻¹ := mul_le_mul_of_nonneg_right hv (inv_nonneg.mpr hr.1.le)
          _ = Real.pi * r := by field_simp [hr.1.ne']
      · have hrnm : r ∉ Ioc 0 (eps0 * R) := hr
        rw [indicator_of_notMem hrnm]
        have hslice : (fun w : ℂ => S.indicator (fun p : ℝ × ℂ => (p.1)⁻¹) (r, w)) = fun _ => 0 := by
          ext w
          exact indicator_of_notMem (by intro h; exact hr ⟨h.1, h.2.1⟩) _
        rw [hslice, integral_zero]
    refine hle_int.trans ?_
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (mul_nonneg eps0_pos.le hR.le),
      intervalIntegral.integral_const_mul, integral_id]
    have : Real.pi * (((eps0 * R) ^ 2 - 0 ^ 2) / 2) = (Real.pi / 2) * eps0 ^ 2 * R ^ 2 := by ring
    linarith
  exact hle_S.trans hS_eval

/-! ## Section 4: Shifted-Congruence Riemann-Sum Asymptotic -/

/-- Volume of `{q ∈ omegaSet R | q.1 ≤ 96}` is uniformly bounded by `96^3 * π`. -/
private lemma volume_omegaSet_small_le (R : ℝ) :
    volume {q : ℝ × ℂ | q ∈ omegaSet R ∧ q.1 ≤ 96} ≤ ENNReal.ofReal (Real.pi * 96 ^ 3) := by
  have hsub : {q : ℝ × ℂ | q ∈ omegaSet R ∧ q.1 ≤ 96} ⊆
      Ioc (0 : ℝ) 96 ×ˢ {w : ℂ | ‖w‖ ^ 2 ≤ 96 ^ 2} := by
    intro q ⟨hq, hq96⟩
    refine ⟨⟨hq.1, hq96⟩, ?_⟩
    have : q.1 ^ 2 ≤ 96 ^ 2 := pow_le_pow_left₀ hq.1.le hq96 2
    exact hq.2.1.trans this
  refine (measure_mono hsub).trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero]
  have hw : volume {w : ℂ | ‖w‖ ^ 2 ≤ 96 ^ 2} ≤ ENNReal.ofReal (Real.pi * (96 ^ 2 - 0)) := by
    have h0 := volume_closed_annulus_le 0 (96 ^ 2) (by positivity)
    simpa [sq_nonneg] using h0
  calc ENNReal.ofReal 96 * volume {w : ℂ | ‖w‖ ^ 2 ≤ 96 ^ 2}
      ≤ ENNReal.ofReal 96 * ENNReal.ofReal (Real.pi * (96 ^ 2 - 0)) := by gcongr
    _ = ENNReal.ofReal (Real.pi * 96 ^ 3) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

/-- Linear change of variables for Bochner integrals over `ℝ × ℂ`. -/
private lemma integral_comp_linearEquiv_rc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (ℝ × ℂ) ≃ₗ[ℝ] (ℝ × ℂ)) (f : ℝ × ℂ → E) :
    ∫ p : ℝ × ℂ, f (e p) = |(LinearMap.det (e : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)))|⁻¹ • ∫ q : ℝ × ℂ, f q := by
  have : (volume : Measure (ℝ × ℂ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  let eM : (ℝ × ℂ) ≃ᵐ (ℝ × ℂ) := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hdet_ne : LinearMap.det (e : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) ≠ 0 := by
    have h1 : LinearMap.det (e.symm : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) *
        LinearMap.det (e : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) = 1 := by
      rw [← LinearMap.det_comp, LinearEquiv.symm_comp, LinearMap.det_id]
    intro h0; rw [h0, mul_zero] at h1; norm_num at h1
  have hmap : Measure.map eM volume =
      ENNReal.ofReal |(LinearMap.det (e : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne
  have h1 := (MeasureTheory.integral_map_equiv (μ := volume) eM f).symm
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv] at h1
  exact h1

/-- Linear change of variables for integrability over `ℝ × ℂ`. -/
private lemma integrable_comp_linearEquiv_rc {E : Type*} [NormedAddCommGroup E]
    (e : (ℝ × ℂ) ≃ₗ[ℝ] (ℝ × ℂ)) {f : ℝ × ℂ → E} (hf : Integrable f volume) :
    Integrable (fun p : ℝ × ℂ => f (e p)) volume := by
  have : (volume : Measure (ℝ × ℂ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  let eM : (ℝ × ℂ) ≃ᵐ (ℝ × ℂ) := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hdet_ne : LinearMap.det (e : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) ≠ 0 := by
    have h1 : LinearMap.det (e.symm : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) *
        LinearMap.det (e : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) = 1 := by
      rw [← LinearMap.det_comp, LinearEquiv.symm_comp, LinearMap.det_id]
    intro h0; rw [h0, mul_zero] at h1; norm_num at h1
  have hmap : Measure.map eM volume =
      ENNReal.ofReal |(LinearMap.det (e : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne
  have hsmul : Integrable f (Measure.map eM volume) := by
    rw [hmap]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact (MeasureTheory.integrable_map_equiv eM f).mp hsmul

/-- Change of variables `q = embedMap p` for integrals over `ℝ × ℂ`. -/
private lemma integral_comp_embedMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℂ → E) :
    ∫ p : ℝ × ℂ, f (embedMap p) = (Real.sqrt 27)⁻¹ • ∫ q : ℝ × ℂ, f q := by
  let e : (ℝ × ℂ) ≃ₗ[ℝ] (ℝ × ℂ) := LinearEquiv.ofBijective embedMap embedMap_bijective
  have he_eq : (⇑e : ℝ × ℂ → ℝ × ℂ) = ⇑embedMap := rfl
  rw [← he_eq, integral_comp_linearEquiv_rc e f]
  have hdet : |(LinearMap.det (e : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)))| = Real.sqrt 27 := by
    have : (e : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) = embedMap := rfl
    rw [this, det_embedMap, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
  rw [hdet]

/-- Scaling change of variables `q ↦ lam • q` on `omegaSet (lam * R)` for `omegaGrossen`. -/
private lemma setIntegral_omegaGrossen_smul {lam R : ℝ} (hlam : 0 < lam) (μ : ℝ) (k : ℤ) :
    ∫ q in omegaSet (lam * R), omegaGrossen μ k q =
      ((lam ^ 3 : ℝ) : ℂ) * ∫ q in omegaSet R, omegaGrossen μ k q := by
  let e : (ℝ × ℂ) ≃ₗ[ℝ] (ℝ × ℂ) := LinearEquiv.smulOfNeZero ℝ (ℝ × ℂ) lam hlam.ne'
  have hfin : Module.finrank ℝ (ℝ × ℂ) = 3 := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
  have hdet : LinearMap.det (e : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) = lam ^ 3 := by
    have hsmul : (e : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) = lam • LinearMap.id := by
      ext p <;> rfl
    rw [hsmul, LinearMap.det_smul, LinearMap.det_id, mul_one, hfin]
  have hchg := integral_comp_linearEquiv_rc e
    ((omegaSet (lam * R)).indicator (omegaGrossen μ k))
  have hpre : ∀ q : ℝ × ℂ,
      (omegaSet (lam * R)).indicator (omegaGrossen μ k) (e q) =
      (omegaSet R).indicator (omegaGrossen μ k) q := by
    intro q
    change (omegaSet (lam * R)).indicator (omegaGrossen μ k) (lam • q) = _
    by_cases hq : q ∈ omegaSet R
    · rw [indicator_of_mem ((mem_omegaSet_smul hlam q).mpr hq), indicator_of_mem hq,
        omegaGrossen_smul hlam]
    · rw [indicator_of_notMem (mt (mem_omegaSet_smul hlam q).mp hq), indicator_of_notMem hq]
  simp_rw [hpre] at hchg
  rw [integral_indicator (measurableSet_omegaSet R),
    integral_indicator (measurableSet_omegaSet (lam * R)), hdet,
    abs_of_pos (pow_pos hlam 3)] at hchg
  rw [hchg, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (pow_pos hlam 3).ne', Complex.ofReal_one, one_mul]

lemma norm_omegaGrossen_sub_le (μ : ℝ) (k : ℤ) :
    ∃ L > 0, ∀ {R : ℝ} {q q0 : ℝ × ℂ}, q ∈ omegaSet R → 96 < q.1 →
      |q.1 - q0.1| ≤ 4 → ‖q.2 - q0.2‖ ≤ 6 →
      ‖omegaGrossen μ k q - omegaGrossen μ k q0‖ ≤ L / q.1 :=
  ⟨omegaGrossenLip μ k, omegaGrossenLip_pos μ k, norm_omegaGrossen_sub_le_explicit μ k⟩

/-- Explicit error constant for `sum_omegaGrossen_congr_sub_integral`, linear in `omegaGrossenLip μ k`. -/
noncomputable def omegaGrossenCongrConst (M : ℕ) (μ : ℝ) (k : ℤ) : ℝ :=
  max
    ((Real.sqrt 27)⁻¹ *
      (2 * (27000 * Real.pi) + 2 * (Real.pi * 96 ^ 3) + omegaGrossenLip μ k * ((Real.pi / 2) * eps0 ^ 2)) + 1)
    (((fundDomainFinset ((20 * (M : ℝ)) ^ 3)).card : ℝ) + gamma0 * (20 : ℝ) ^ 3 + 1)

lemma omegaGrossenCongrConst_pos (M : ℕ) (μ : ℝ) (k : ℤ) : 0 < omegaGrossenCongrConst M μ k := by
  unfold omegaGrossenCongrConst
  have h1 : 0 < (Real.sqrt 27)⁻¹ *
      (2 * (27000 * Real.pi) + 2 * (Real.pi * 96 ^ 3) + omegaGrossenLip μ k * ((Real.pi / 2) * eps0 ^ 2)) + 1 := by
    have := omegaGrossenLip_pos μ k
    have := eps0_pos
    have : 0 < Real.pi := Real.pi_pos
    have : 0 < Real.sqrt 27 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  exact lt_of_lt_of_le h1 (le_max_left _ _)

/-- **Core Shifted-Congruence Riemann-Sum Asymptotic (Explicit Constant)**: -/
theorem sum_omegaGrossen_congr_sub_integral_explicit (M : ℕ) (hM : 1 ≤ M) (r : CubicInt) (μ : ℝ) (k : ℤ) :
    ∀ X ≥ 1,
      ‖(∑ z ∈ (fundDomainFinset X).filter (fun z => cubicCongr M z r),
          omegaGrossen μ k (embedMap (toRC z))) -
        (((Real.sqrt 27 * (M : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) *
          ∫ p in omegaSet (X ^ ((1 : ℝ) / 3)), omegaGrossen μ k p‖ ≤
      omegaGrossenCongrConst M μ k * X ^ ((2 : ℝ) / 3) := by
  set L : ℝ := omegaGrossenLip μ k
  have hLpos : 0 < L := omegaGrossenLip_pos μ k
  have hLip : ∀ {R : ℝ} {q q0 : ℝ × ℂ}, q ∈ omegaSet R → 96 < q.1 →
      |q.1 - q0.1| ≤ 4 → ‖q.2 - q0.2‖ ≤ 6 →
      ‖omegaGrossen μ k q - omegaGrossen μ k q0‖ ≤ L / q.1 :=
    fun hq hq96 hr hw => norm_omegaGrossen_sub_le_explicit μ k hq hq96 hr hw
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hs27 : 0 < Real.sqrt 27 := Real.sqrt_pos.mpr (by norm_num)
  set C_large : ℝ := (Real.sqrt 27)⁻¹ *
    (2 * (27000 * Real.pi) + 2 * (Real.pi * 96 ^ 3) + L * ((Real.pi / 2) * eps0 ^ 2)) + 1
  set C_small : ℝ := ((fundDomainFinset ((20 * (M : ℝ)) ^ 3)).card : ℝ) +
    gamma0 * (20 : ℝ) ^ 3 + 1
  change ∀ X ≥ 1,
    ‖(∑ z ∈ (fundDomainFinset X).filter (fun z => cubicCongr M z r),
        omegaGrossen μ k (embedMap (toRC z))) -
      (((Real.sqrt 27 * (M : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) *
        ∫ p in omegaSet (X ^ ((1 : ℝ) / 3)), omegaGrossen μ k p‖ ≤
    max C_large C_small * X ^ ((2 : ℝ) / 3)
  intro X hX1
  set R : ℝ := X ^ ((1 : ℝ) / 3)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by linarith) _
  have hR3 : R ^ 3 = X := by
    unfold R
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ X)]
    norm_num
  have hR2 : R ^ 2 = X ^ ((2 : ℝ) / 3) := by
    unfold R
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ X)]
    norm_num
  set R' : ℝ := R / (M : ℝ)
  have hR'_pos : 0 < R' := div_pos hR_pos hMpos
  have hR_eq : R = (M : ℝ) * R' := by unfold R'; field_simp [hMpos.ne']
  by_cases hsmall : R' < 20
  · -- Small regime `X < (20 M)^3`: trivial bound by `C_small * X^(2/3)`.
    have hX_le : X ≤ (20 * (M : ℝ)) ^ 3 := by
      have hR_le : R ≤ 20 * (M : ℝ) := by
        have := (div_lt_iff₀ hMpos).mp hsmall; linarith
      rw [← hR3]; exact pow_le_pow_left₀ hR_pos.le hR_le 3
    have hsum_le : ‖∑ z ∈ (fundDomainFinset X).filter (fun z => cubicCongr M z r),
        omegaGrossen μ k (embedMap (toRC z))‖ ≤
        ((fundDomainFinset ((20 * (M : ℝ)) ^ 3)).card : ℝ) := by
      calc ‖∑ z ∈ (fundDomainFinset X).filter (fun z => cubicCongr M z r),
              omegaGrossen μ k (embedMap (toRC z))‖
          ≤ ∑ z ∈ (fundDomainFinset X).filter (fun z => cubicCongr M z r),
              ‖omegaGrossen μ k (embedMap (toRC z))‖ := norm_sum_le _ _
        _ ≤ ∑ _z ∈ (fundDomainFinset X).filter (fun z => cubicCongr M z r), (1 : ℝ) :=
              Finset.sum_le_sum (fun z _ => norm_omegaGrossen_le_one μ k _)
        _ = (((fundDomainFinset X).filter (fun z => cubicCongr M z r)).card : ℝ) := by simp
        _ ≤ ((fundDomainFinset X).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        _ ≤ ((fundDomainFinset ((20 * (M : ℝ)) ^ 3)).card : ℝ) := by
              exact_mod_cast idealCount_mono hX_le
    have hint_le : ‖(((Real.sqrt 27 * (M : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) *
        ∫ p in omegaSet R, omegaGrossen μ k p‖ ≤ gamma0 * (20 : ℝ) ^ 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖∫ p in omegaSet R, omegaGrossen μ k p‖ ≤ (volume (omegaSet R)).toReal := by
        have := norm_setIntegral_le_of_norm_le_const (hs := by rw [volume_omegaSet hR_pos]; exact ENNReal.ofReal_lt_top)
          (C := (1 : ℝ)) (fun p _ => norm_omegaGrossen_le_one μ k p)
        simpa [Measure.real_def] using this
      have hlog_pos : 0 < Real.log eps0 := Real.log_pos eps0_gt_one
      have hgamma0_pos : 0 < gamma0 := by unfold gamma0; exact div_pos (mul_pos Real.pi_pos hlog_pos) hs27
      have hvol_eq : Real.pi * Real.log eps0 * X = Real.sqrt 27 * gamma0 * X := by
        unfold gamma0; field_simp [hs27.ne']
      rw [volume_omegaSet hR_pos,
        ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg Real.pi_pos.le hlog_pos.le) (pow_pos hR_pos 3).le),
        hR3, hvol_eq] at h1
      calc (Real.sqrt 27 * (M : ℝ) ^ 3)⁻¹ * ‖∫ p in omegaSet R, omegaGrossen μ k p‖
          ≤ (Real.sqrt 27 * (M : ℝ) ^ 3)⁻¹ * (Real.sqrt 27 * gamma0 * X) := by gcongr
        _ = gamma0 * (X / (M : ℝ) ^ 3) := by field_simp [hs27.ne', (pow_pos hMpos 3).ne']
        _ ≤ gamma0 * ((20 * (M : ℝ)) ^ 3 / (M : ℝ) ^ 3) := by
              have hgn := hgamma0_pos.le; gcongr
        _ = gamma0 * (20 : ℝ) ^ 3 := by
              rw [mul_pow]; field_simp [(pow_pos hMpos 3).ne']
    have hX23_ge : (1 : ℝ) ≤ X ^ ((2 : ℝ) / 3) := Real.one_le_rpow hX1 (by norm_num)
    have hCs_nonneg : 0 ≤ C_small := by
      have hgamma0_pos : 0 < gamma0 := by
        unfold gamma0; exact div_pos (mul_pos Real.pi_pos (Real.log_pos eps0_gt_one)) hs27
      unfold C_small
      have hcard_nn : (0 : ℝ) ≤ ((fundDomainFinset ((20 * (M : ℝ)) ^ 3)).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc ‖(∑ z ∈ (fundDomainFinset X).filter (fun z => cubicCongr M z r),
            omegaGrossen μ k (embedMap (toRC z))) -
          (((Real.sqrt 27 * (M : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) * ∫ p in omegaSet R, omegaGrossen μ k p‖
        ≤ ‖∑ z ∈ (fundDomainFinset X).filter (fun z => cubicCongr M z r),
            omegaGrossen μ k (embedMap (toRC z))‖ +
          ‖(((Real.sqrt 27 * (M : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) * ∫ p in omegaSet R, omegaGrossen μ k p‖ :=
          norm_sub_le _ _
      _ ≤ C_small := by unfold C_small; linarith
      _ ≤ C_small * X ^ ((2 : ℝ) / 3) := le_mul_of_one_le_right hCs_nonneg hX23_ge
      _ ≤ max C_large C_small * X ^ ((2 : ℝ) / 3) := by gcongr; exact le_max_right _ _
  · -- Large regime `20 ≤ R'`: shifted unit-cube Riemann sum!
    push Not at hsmall
    set r' : CubicInt := cubicMod M r
    have hfilt_eq : (fundDomainFinset X).filter (fun z => cubicCongr M z r) =
        (fundDomainFinset X).filter (fun z => cubicCongr M z r') := by
      ext z; simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      exact ⟨fun h => cubicCongr_trans h (cubicCongr_cubicMod r),
        fun h => cubicCongr_trans h (cubicCongr_symm (cubicCongr_cubicMod r))⟩
    rw [hfilt_eq]
    set v : ℝ × ℂ := (M : ℝ)⁻¹ • toRC r'
    let toW : CubicInt → CubicInt := fun z =>
      ⟨(z.a - r'.a) / (M : ℤ), (z.b - r'.b) / (M : ℤ), (z.c - r'.c) / (M : ℤ)⟩
    let fromW : CubicInt → CubicInt := fun w => r' + CubicInt.ofInt (M : ℤ) * w
    set W : Finset CubicInt := ((fundDomainFinset X).filter (fun z => cubicCongr M z r')).image toW
    have hfrom_to : ∀ z, cubicCongr M z r' → fromW (toW z) = z := by
      intro z ⟨⟨ka, ha⟩, ⟨kb, hb⟩, ⟨kc, hc⟩⟩
      have hMne : (M : ℤ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
      refine CubicInt.ext ?_ ?_ ?_
      · simp only [fromW, toW, CubicInt.add_a, CubicInt.mul_a, CubicInt.ofInt, zero_mul, add_zero,
          ha, Int.mul_ediv_cancel_left _ hMne]; linarith
      · simp only [fromW, toW, CubicInt.add_b, CubicInt.mul_b, CubicInt.ofInt, zero_mul, add_zero,
          hb, Int.mul_ediv_cancel_left _ hMne]; linarith
      · simp only [fromW, toW, CubicInt.add_c, CubicInt.mul_c, CubicInt.ofInt, zero_mul, add_zero,
          hc, Int.mul_ediv_cancel_left _ hMne]; linarith
    have hto_from : ∀ w : CubicInt, toW (fromW w) = w := by
      intro w
      have hMne : (M : ℤ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
      refine CubicInt.ext ?_ ?_ ?_
      · simp only [toW, fromW, CubicInt.add_a, CubicInt.mul_a, CubicInt.ofInt, zero_mul, mul_zero, add_zero,
          Int.mul_ediv_cancel_left _ hMne, add_sub_cancel_left]
      · simp only [toW, fromW, CubicInt.add_b, CubicInt.mul_b, CubicInt.ofInt, zero_mul, mul_zero, add_zero,
          Int.mul_ediv_cancel_left _ hMne, add_sub_cancel_left]
      · simp only [toW, fromW, CubicInt.add_c, CubicInt.mul_c, CubicInt.ofInt, zero_mul, add_zero,
          Int.mul_ediv_cancel_left _ hMne, add_sub_cancel_left]
    have hfrom_embed : ∀ w : CubicInt,
        embedMap (toRC (fromW w)) = (M : ℝ) • embedMap (v + toRC w) := by
      intro w
      simp only [fromW, toRC_add, toRC_ofNat_mul, map_add, map_smul, v, smul_add,
        smul_inv_smul₀ hMpos.ne']
    have hmem_W_iff : ∀ w : CubicInt, w ∈ W ↔ embedMap (v + toRC w) ∈ omegaSet R' := by
      intro w
      constructor
      · intro hw
        rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
        rcases Finset.mem_filter.mp hz with ⟨hzf, hzc⟩
        have hz_eq : fromW (toW z) = z := hfrom_to z hzc
        have hom : embedMap (toRC z) ∈ omegaSet R := by
          rw [mem_omegaSet_toRC, hR3]
          exact hzf
        rw [← hz_eq, hfrom_embed, hR_eq, mem_omegaSet_smul hMpos] at hom
        exact hom
      · intro hom
        have hcongr : cubicCongr M (fromW w) r' := by
          refine ⟨⟨w.a, ?_⟩, ⟨w.b, ?_⟩, ⟨w.c, ?_⟩⟩
          · simp [fromW, CubicInt.add_a, CubicInt.mul_a, CubicInt.ofInt]
          · simp [fromW, CubicInt.add_b, CubicInt.mul_b, CubicInt.ofInt]
          · simp [fromW, CubicInt.add_c, CubicInt.mul_c, CubicInt.ofInt]
        have hzf : fromW w ∈ fundDomainFinset X := by
          rw [← hR3, ← mem_omegaSet_toRC, hfrom_embed, hR_eq,
            mem_omegaSet_smul hMpos]
          exact hom
        exact Finset.mem_image.mpr ⟨fromW w, Finset.mem_filter.mpr ⟨hzf, hcongr⟩, hto_from w⟩
    -- Rewrite the discrete sum over `W`!
    have hsum_W :
        ∑ z ∈ (fundDomainFinset X).filter (fun z => cubicCongr M z r'),
          omegaGrossen μ k (embedMap (toRC z)) =
        ∑ w ∈ W, omegaGrossen μ k (embedMap (v + toRC w)) := by
      refine Finset.sum_bij (fun z _ => toW z)
        (fun z hz => Finset.mem_image.mpr ⟨z, hz, rfl⟩)
        (fun z₁ hz₁ z₂ hz₂ h => by
          rw [← hfrom_to z₁ (Finset.mem_filter.mp hz₁).2,
              ← hfrom_to z₂ (Finset.mem_filter.mp hz₂).2, h])
        (fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
          exact ⟨z, hz, rfl⟩)
        (fun z hz => by
          have hz_eq := hfrom_to z (Finset.mem_filter.mp hz).2
          conv_lhs => rw [← hz_eq]
          rw [hfrom_embed, omegaGrossen_smul hMpos])
    -- Rewrite the integral over `omegaSet R` to `embedMap ⁻¹' (omegaSet R')`!
    have hint_eq :
        (((Real.sqrt 27 * (M : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) * ∫ q in omegaSet R, omegaGrossen μ k q =
        ∫ p in embedMap ⁻¹' (omegaSet R'), omegaGrossen μ k (embedMap p) := by
      rw [hR_eq, setIntegral_omegaGrossen_smul hMpos]
      have hscale : (((Real.sqrt 27 * (M : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) * (((M : ℝ) ^ 3 : ℝ) : ℂ) =
          (((Real.sqrt 27)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        field_simp [hs27.ne', (pow_pos hMpos 3).ne']
      rw [← mul_assoc, hscale]
      have hchg := integral_comp_embedMap ((omegaSet R').indicator (omegaGrossen μ k))
      have hpre : (fun p : ℝ × ℂ => (omegaSet R').indicator (omegaGrossen μ k) (embedMap p)) =
          (embedMap ⁻¹' (omegaSet R')).indicator (fun p => omegaGrossen μ k (embedMap p)) := by
        ext p; by_cases h : embedMap p ∈ omegaSet R' <;> simp [indicator, h]
      rw [hpre, integral_indicator (measurableSet_omegaSet R'),
        integral_indicator (embedMap.continuous_of_finiteDimensional.measurable (measurableSet_omegaSet R')),
        Complex.real_smul] at hchg
      exact hchg.symm
    -- Represent the discrete sum as the integral of a finite-support step function over shifted unit cubes!
    let floorW : ℝ × ℂ → CubicInt := fun p =>
      ⟨⌊p.1 - v.1⌋, ⌊(p.2 - v.2).re⌋, ⌊(p.2 - v.2).im⌋⟩
    let stepFn : ℝ × ℂ → ℂ := fun p =>
      if floorW p ∈ W then omegaGrossen μ k (embedMap (v + toRC (floorW p))) else 0
    have hcube_eq : ∀ w : CubicInt, {p : ℝ × ℂ | floorW p = w} = (fun x => v + x) '' unitCube w := by
      intro w
      ext p
      simp only [mem_ofPred_eq, mem_image]
      constructor
      · intro hfw
        refine ⟨p - v, ?_, add_sub_cancel v p⟩
        rw [← hfw]; exact mem_unitCube_floor (p - v)
      · rintro ⟨x, hx, rfl⟩
        simp only [floorW, Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
        have hmem := mem_unitCube_floor x
        by_contra hne
        exact Set.disjoint_left.mp (unitCube_disjoint hne) hmem hx
    have hstep_eq_sum : ∀ p : ℝ × ℂ,
        stepFn p = ∑ w ∈ W, ((fun x => v + x) '' unitCube w).indicator
          (fun _ => omegaGrossen μ k (embedMap (v + toRC w))) p := by
      intro p
      by_cases hfw : floorW p ∈ W
      · simp only [stepFn, hfw, ↓reduceIte]
        rw [Finset.sum_eq_single (floorW p)]
        · rw [indicator_of_mem (by rw [← hcube_eq]; rfl)]
        · intro w _ hne
          rw [indicator_of_notMem (by rw [← hcube_eq]; exact Ne.symm hne)]
        · intro hnot; exact absurd hfw hnot
      · simp only [stepFn, hfw, ↓reduceIte]
        symm; refine Finset.sum_eq_zero (fun w hw => ?_)
        rw [indicator_of_notMem (by rw [← hcube_eq]; intro heq; exact hfw (heq ▸ hw))]
    have hvol_shift : ∀ w : CubicInt, volume ((fun x => v + x) '' unitCube w) = 1 := by
      intro w
      have : (volume : Measure (ℝ × ℂ)).IsAddLeftInvariant := by
        rw [Measure.volume_eq_prod]; infer_instance
      rw [image_add_left, MeasureTheory.measure_preimage_add, volume_unitCube]
    have hmeas_shift : ∀ w : CubicInt, MeasurableSet ((fun x => v + x) '' unitCube w) := by
      intro w
      rw [image_add_left]
      exact (measurable_const_add (-v)) (measurableSet_unitCube w)
    have hstep_int_each : ∀ w ∈ W, Integrable
        (((fun x => v + x) '' unitCube w).indicator (fun _ => omegaGrossen μ k (embedMap (v + toRC w)))) volume := by
      intro w _
      rw [integrable_indicator_iff (hmeas_shift w)]
      exact integrableOn_const (by rw [hvol_shift w]; exact ENNReal.one_ne_top)
    have hgen_int : ∀ S : Finset CubicInt,
        (∀ w ∈ S, Integrable (((fun x => v + x) '' unitCube w).indicator
          (fun _ => omegaGrossen μ k (embedMap (v + toRC w)))) volume) →
        Integrable (fun p : ℝ × ℂ => ∑ w ∈ S, ((fun x => v + x) '' unitCube w).indicator
          (fun _ => omegaGrossen μ k (embedMap (v + toRC w))) p) volume := by
      intro S
      refine Finset.induction_on S ?_ ?_
      · intro _; simp
      · intro a s ha ih hs
        simp_rw [Finset.sum_insert ha]
        exact (hs a (Finset.mem_insert_self a s)).add
          (ih (fun w hw => hs w (Finset.mem_insert_of_mem hw)))
    have hstep_int : Integrable stepFn volume := by
      have : stepFn = fun p => ∑ w ∈ W, ((fun x => v + x) '' unitCube w).indicator
          (fun _ => omegaGrossen μ k (embedMap (v + toRC w))) p := funext hstep_eq_sum
      rw [this]
      exact hgen_int W hstep_int_each
    have hstep_integral : ∫ p : ℝ × ℂ, stepFn p = ∑ w ∈ W, omegaGrossen μ k (embedMap (v + toRC w)) := by
      have h1 : (fun p : ℝ × ℂ => stepFn p) = fun p => ∑ w ∈ W,
          ((fun x => v + x) '' unitCube w).indicator (fun _ => omegaGrossen μ k (embedMap (v + toRC w))) p :=
        funext hstep_eq_sum
      rw [h1]
      have hgen : ∀ S : Finset CubicInt,
          (∀ w ∈ S, Integrable (((fun x => v + x) '' unitCube w).indicator
            (fun _ => omegaGrossen μ k (embedMap (v + toRC w)))) volume) →
          ∫ p : ℝ × ℂ, ∑ w ∈ S, ((fun x => v + x) '' unitCube w).indicator
            (fun _ => omegaGrossen μ k (embedMap (v + toRC w))) p =
          ∑ w ∈ S, omegaGrossen μ k (embedMap (v + toRC w)) := by
        intro S
        refine Finset.induction_on S ?_ ?_
        · intro _; simp
        · intro a s ha ih hs
          have ha_int := hs a (Finset.mem_insert_self a s)
          have hs_each : ∀ w ∈ s, Integrable (((fun x => v + x) '' unitCube w).indicator
              (fun _ => omegaGrossen μ k (embedMap (v + toRC w)))) volume :=
            fun w hw => hs w (Finset.mem_insert_of_mem hw)
          have hs_int := hgen_int s hs_each
          simp_rw [Finset.sum_insert ha]
          rw [integral_add ha_int hs_int, ih hs_each,
            integral_indicator (hmeas_shift a), setIntegral_const, Measure.real_def, hvol_shift a]
          simp
      exact hgen W hstep_int_each
    -- Integrability of the target indicator.
    have hind_int : Integrable ((embedMap ⁻¹' (omegaSet R')).indicator
        (fun p : ℝ × ℂ => omegaGrossen μ k (embedMap p))) volume := by
      rw [integrable_indicator_iff (embedMap.continuous_of_finiteDimensional.measurable (measurableSet_omegaSet R'))]
      have hfin : volume (embedMap ⁻¹' (omegaSet R')) < ⊤ := by
        have hv := volume_embedMap_image (embedMap ⁻¹' (omegaSet R'))
        rw [Set.image_preimage_eq _ embedMap_bijective.surjective, volume_omegaSet hR'_pos] at hv
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.mul_top (by positivity)] at hv
        exact ENNReal.ofReal_ne_top hv
      refine Integrable.mono' (integrableOn_const hfin.ne (C := (1 : ℝ))) ?_ ?_
      · unfold omegaGrossen
        refine Measurable.aestronglyMeasurable ?_
        have he_meas : Measurable (⇑embedMap) := embedMap.continuous_of_finiteDimensional.measurable
        refine Measurable.mul ?_ ?_
        · exact ((measurable_snd.comp he_meas).div
            (Complex.continuous_ofReal.measurable.comp (measurable_snd.comp he_meas).norm)).pow_const k
        · refine Complex.continuous_exp.measurable.comp ?_
          refine Measurable.mul measurable_const ?_
          exact Complex.continuous_ofReal.measurable.comp
            (Real.measurable_log.comp (((measurable_fst.comp he_meas).pow_const 2).div
              ((measurable_snd.comp he_meas).norm.pow_const 2)))
      · filter_upwards with p; exact norm_omegaGrossen_le_one μ k _
    -- Combine into a single integral difference and apply the 3-term pointwise bound!
    rw [hsum_W, hint_eq, ← hstep_integral, ← integral_indicator
      (embedMap.continuous_of_finiteDimensional.measurable (measurableSet_omegaSet R')),
      ← integral_sub hstep_int hind_int]
    -- Pointwise upper bound function `B(q)` on `ℝ × ℂ`.
    let S_small : Set (ℝ × ℂ) := {q : ℝ × ℂ | q ∈ omegaSet R' ∧ q.1 ≤ 96}
    let B : ℝ × ℂ → ℝ := fun q =>
      (weberShellSet R').indicator (fun _ => (2 : ℝ)) q +
      S_small.indicator (fun _ => (2 : ℝ)) q +
      (omegaSet R').indicator (fun q => L * (q.1)⁻¹) q
    have hmeas_shell : MeasurableSet (weberShellSet R') := by
      unfold weberShellSet shell0 shell1 shell2 weberShell3
      refine MeasurableSet.union (MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_) ?_
      · exact (measurableSet_le measurable_fst.abs measurable_const).inter
          (measurableSet_le (continuous_norm.measurable.comp measurable_snd) measurable_const)
      · exact (measurableSet_le measurable_const measurable_fst).inter
          ((measurableSet_le measurable_fst measurable_const).inter
            (measurableSet_le (((continuous_norm.measurable.comp measurable_snd).pow_const 2).sub
              (measurable_fst.pow_const 2)).abs measurable_const))
      · exact (measurableSet_le measurable_const measurable_fst).inter
          ((measurableSet_le measurable_fst measurable_const).inter
            (measurableSet_le (((continuous_norm.measurable.comp measurable_snd).pow_const 2).sub
              (measurable_const.mul (measurable_fst.pow_const 2))).abs measurable_const))
      · exact (measurableSet_le measurable_const measurable_fst).inter
          ((measurableSet_le measurable_fst measurable_const).inter
            (measurableSet_le ((measurable_fst.mul
              ((continuous_norm.measurable.comp measurable_snd).pow_const 2)).sub measurable_const).abs
              measurable_const))
    have hmeas_small : MeasurableSet S_small :=
      (measurableSet_omegaSet R').inter (measurableSet_le measurable_fst measurable_const)
    have hpt : ∀ p : ℝ × ℂ,
        ‖stepFn p - (embedMap ⁻¹' (omegaSet R')).indicator
          (fun p => omegaGrossen μ k (embedMap p)) p‖ ≤ B (embedMap p) := by
      intro p
      set w := floorW p
      set q := embedMap p
      set q0 := embedMap (v + toRC w)
      have hpv : p - v ∈ unitCube w := mem_unitCube_floor (p - v)
      have hdist := embedMap_unitCube_dist hpv
      have hdiff_eq : q - q0 = embedMap (p - v) - embedMap (toRC w) := by
        simp only [q, q0, map_sub, map_add]; abel
      have hr_dist : |q.1 - q0.1| ≤ 4 := by
        have h1 : q.1 - q0.1 = (embedMap (p - v)).1 - sigmaReal w := by
          have := congrArg Prod.fst hdiff_eq
          simpa [embedMap_toRC] using this
        rw [h1]; exact hdist.1
      have hw_dist : ‖q.2 - q0.2‖ ≤ 6 := by
        have h2 : q.2 - q0.2 = (embedMap (p - v)).2 - sigma1 w := by
          have := congrArg Prod.snd hdiff_eq
          simpa [embedMap_toRC] using this
        rw [h2]; exact hdist.2
      have hB_nn : ∀ (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ a + b + c := fun a b c ha hb hc => by linarith
      have h1_nn : 0 ≤ (weberShellSet R').indicator (fun _ => (2 : ℝ)) q :=
        indicator_nonneg (fun _ _ => by norm_num) q
      have h2_nn : 0 ≤ S_small.indicator (fun _ => (2 : ℝ)) q :=
        indicator_nonneg (fun _ _ => by norm_num) q
      have h3_nn : 0 ≤ (omegaSet R').indicator (fun q => L * (q.1)⁻¹) q :=
        indicator_nonneg (fun (x : ℝ × ℂ) (hx : x ∈ omegaSet R') => mul_nonneg hLpos.le (inv_nonneg.mpr hx.1.le)) q
      by_cases hq : q ∈ omegaSet R' <;> by_cases hq0 : q0 ∈ omegaSet R'
      · -- Both inside `omegaSet R'`.
        have hw_mem : w ∈ W := (hmem_W_iff w).mpr hq0
        have hlhs : stepFn p - (embedMap ⁻¹' (omegaSet R')).indicator
            (fun p => omegaGrossen μ k (embedMap p)) p =
            omegaGrossen μ k q0 - omegaGrossen μ k q := by
          simp only [stepFn, w, hw_mem, ↓reduceIte, indicator_of_mem (show p ∈ embedMap ⁻¹' (omegaSet R') from hq), q, q0]
        rw [hlhs, norm_sub_rev]
        by_cases hq96 : q.1 ≤ 96
        · have hsm : q ∈ S_small := ⟨hq, hq96⟩
          have hnorm2 : ‖omegaGrossen μ k q - omegaGrossen μ k q0‖ ≤ 2 := by
            calc ‖omegaGrossen μ k q - omegaGrossen μ k q0‖
                ≤ ‖omegaGrossen μ k q‖ + ‖omegaGrossen μ k q0‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := add_le_add (norm_omegaGrossen_le_one μ k q) (norm_omegaGrossen_le_one μ k q0)
              _ = 2 := by norm_num
          change ‖omegaGrossen μ k q - omegaGrossen μ k q0‖ ≤
            (weberShellSet R').indicator (fun _ => (2 : ℝ)) q +
            S_small.indicator (fun _ => (2 : ℝ)) q +
            (omegaSet R').indicator (fun q => L * (q.1)⁻¹) q
          rw [indicator_of_mem hsm]
          linarith
        · push Not at hq96
          have hlip := hLip hq hq96 hr_dist hw_dist
          change ‖omegaGrossen μ k q - omegaGrossen μ k q0‖ ≤
            (weberShellSet R').indicator (fun _ => (2 : ℝ)) q +
            S_small.indicator (fun _ => (2 : ℝ)) q +
            (omegaSet R').indicator (fun q => L * (q.1)⁻¹) q
          rw [indicator_of_mem hq, ← div_eq_mul_inv]
          linarith
      · -- `q ∈ omegaSet R'`, `q0 ∉ omegaSet R'` → `q ∈ weberShellSet R'`.
        have hsh : q ∈ weberShellSet R' :=
          mem_weberShellSet_of_dist hsmall hr_dist hw_dist ⟨fun _ => hq0, fun _ => hq⟩
        have hw_nmem : w ∉ W := mt (hmem_W_iff w).mp hq0
        have hlhs : stepFn p - (embedMap ⁻¹' (omegaSet R')).indicator
            (fun p => omegaGrossen μ k (embedMap p)) p = -omegaGrossen μ k q := by
          simp only [stepFn, w, hw_nmem, ↓reduceIte, indicator_of_mem (show p ∈ embedMap ⁻¹' (omegaSet R') from hq),
            zero_sub, q]
        rw [hlhs, norm_neg]
        change ‖omegaGrossen μ k q‖ ≤
          (weberShellSet R').indicator (fun _ => (2 : ℝ)) q +
          S_small.indicator (fun _ => (2 : ℝ)) q +
          (omegaSet R').indicator (fun q => L * (q.1)⁻¹) q
        rw [indicator_of_mem hsh]
        linarith [norm_omegaGrossen_le_one μ k q]
      · -- `q ∉ omegaSet R'`, `q0 ∈ omegaSet R'` → `q ∈ weberShellSet R'`.
        have hsh : q ∈ weberShellSet R' :=
          mem_weberShellSet_of_dist hsmall hr_dist hw_dist ⟨fun h => absurd h hq, fun h => absurd hq0 h⟩
        have hw_mem : w ∈ W := (hmem_W_iff w).mpr hq0
        have hlhs : stepFn p - (embedMap ⁻¹' (omegaSet R')).indicator
            (fun p => omegaGrossen μ k (embedMap p)) p = omegaGrossen μ k q0 := by
          simp only [stepFn, w, hw_mem, ↓reduceIte, indicator_of_notMem (show p ∉ embedMap ⁻¹' (omegaSet R') from hq),
            sub_zero, q0]
        rw [hlhs]
        change ‖omegaGrossen μ k q0‖ ≤
          (weberShellSet R').indicator (fun _ => (2 : ℝ)) q +
          S_small.indicator (fun _ => (2 : ℝ)) q +
          (omegaSet R').indicator (fun q => L * (q.1)⁻¹) q
        rw [indicator_of_mem hsh]
        linarith [norm_omegaGrossen_le_one μ k q0]
      · -- Both outside `omegaSet R'`.
        have hw_nmem : w ∉ W := mt (hmem_W_iff w).mp hq0
        have hlhs : stepFn p - (embedMap ⁻¹' (omegaSet R')).indicator
            (fun p => omegaGrossen μ k (embedMap p)) p = 0 := by
          simp only [stepFn, w, hw_nmem, ↓reduceIte, indicator_of_notMem (show p ∉ embedMap ⁻¹' (omegaSet R') from hq),
            sub_self]
        rw [hlhs, norm_zero]
        exact hB_nn _ _ _ h1_nn h2_nn h3_nn
    -- Integrability of `B` and `B ∘ embedMap`.
    have hB1_int : Integrable ((weberShellSet R').indicator (fun _ => (2 : ℝ))) volume := by
      rw [integrable_indicator_iff hmeas_shell]
      exact integrableOn_const (lt_of_le_of_lt (volume_weberShellSet_le hsmall) ENNReal.ofReal_lt_top).ne
    have hB2_int : Integrable (S_small.indicator (fun _ => (2 : ℝ))) volume := by
      rw [integrable_indicator_iff hmeas_small]
      exact integrableOn_const (lt_of_le_of_lt (volume_omegaSet_small_le R') ENNReal.ofReal_lt_top).ne
    have hB3_int : Integrable ((omegaSet R').indicator (fun q : ℝ × ℂ => L * (q.1)⁻¹)) volume := by
      have h1 : Integrable ((omegaSet R').indicator (fun q : ℝ × ℂ => (q.1)⁻¹)) volume := by
        rw [integrable_indicator_iff (measurableSet_omegaSet R')]
        set S : Set (ℝ × ℂ) := {p : ℝ × ℂ | 0 < p.1 ∧ p.1 ≤ eps0 * R' ∧ ‖p.2‖ ^ 2 ≤ p.1 ^ 2}
        have hsub : omegaSet R' ⊆ S := by
          intro p hp
          refine ⟨hp.1, ?_, hp.2.1⟩
          have hcube : p.1 ^ 3 ≤ (eps0 * R') ^ 3 := by
            have h1 : p.1 ^ 3 < eps0 ^ 3 * (p.1 * ‖p.2‖ ^ 2) := by
              have := mul_lt_mul_of_pos_left hp.2.2.1 hp.1; linarith
            have h2 : eps0 ^ 3 * (p.1 * ‖p.2‖ ^ 2) ≤ (eps0 * R') ^ 3 := by
              rw [mul_pow]; exact mul_le_mul_of_nonneg_left hp.2.2.2 (pow_pos eps0_pos 3).le
            linarith
          by_contra hgt; push Not at hgt
          have := pow_lt_pow_left₀ hgt (mul_nonneg eps0_pos.le hR'_pos.le) (by norm_num : 3 ≠ 0)
          linarith
        have hmeas_S : MeasurableSet S := by
          have hSeq : S = {p : ℝ × ℂ | 0 < p.1} ∩ ({p : ℝ × ℂ | p.1 ≤ eps0 * R'} ∩
              {p : ℝ × ℂ | ‖p.2‖ ^ 2 ≤ p.1 ^ 2}) := by
            ext p; simp [S]
          rw [hSeq]
          exact (measurableSet_lt measurable_const measurable_fst).inter
            ((measurableSet_le measurable_fst measurable_const).inter
              (measurableSet_le (continuous_norm.measurable.comp measurable_snd |>.pow_const 2)
                (measurable_fst.pow_const 2)))
        have hdisk_le : ∀ r : ℝ, volume {w : ℂ | ‖w‖ ^ 2 ≤ r ^ 2} ≤ ENNReal.ofReal (Real.pi * r ^ 2) := by
          intro r
          have h0 := volume_closed_annulus_le 0 (r ^ 2) (sq_nonneg r)
          simpa [sq_nonneg, sub_zero] using h0
        have hS_int : Integrable (S.indicator (fun p : ℝ × ℂ => (p.1)⁻¹)) volume := by
          rw [Measure.volume_eq_prod]
          refine integrable_prod_iff ?_ |>.mpr ⟨?_, ?_⟩
          · exact ((measurable_fst.inv).indicator hmeas_S).aestronglyMeasurable
          · filter_upwards with r
            by_cases hr : 0 < r ∧ r ≤ eps0 * R'
            · have hslice : (fun w : ℂ => S.indicator (fun p : ℝ × ℂ => (p.1)⁻¹) (r, w)) =
                  {w : ℂ | ‖w‖ ^ 2 ≤ r ^ 2}.indicator (fun _ => r⁻¹) := by
                ext w; by_cases hw : ‖w‖ ^ 2 ≤ r ^ 2 <;> simp [S, indicator, hr, hw]
              rw [hslice, integrable_indicator_iff (measurableSet_le (continuous_norm.measurable.pow_const 2) measurable_const)]
              exact integrableOn_const (lt_of_le_of_lt (hdisk_le r) ENNReal.ofReal_lt_top).ne
            · have hslice : (fun w : ℂ => S.indicator (fun p : ℝ × ℂ => (p.1)⁻¹) (r, w)) = 0 := by
                ext w; exact indicator_of_notMem (by intro h; exact hr ⟨h.1, h.2.1⟩) _
              rw [hslice]; exact integrable_zero _ _ _
          · have hdom : Integrable ((Ioc 0 (eps0 * R')).indicator (fun r : ℝ => Real.pi * r)) volume := by
              rw [integrable_indicator_iff measurableSet_Ioc]
              exact (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
            refine Integrable.mono' hdom (((measurable_fst.inv).indicator hmeas_S).norm.aestronglyMeasurable).integral_prod_right' ?_
            filter_upwards with r
            rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
            by_cases hr : 0 < r ∧ r ≤ eps0 * R'
            · have hrm : r ∈ Ioc 0 (eps0 * R') := hr
              rw [indicator_of_mem hrm]
              have hslice : (fun w : ℂ => ‖S.indicator (fun p : ℝ × ℂ => (p.1)⁻¹) (r, w)‖) =
                  {w : ℂ | ‖w‖ ^ 2 ≤ r ^ 2}.indicator (fun _ => r⁻¹) := by
                ext w; by_cases hw : ‖w‖ ^ 2 ≤ r ^ 2
                · simp [S, indicator, hr, hw, Real.norm_eq_abs, hr.1.le]
                · simp [S, indicator, hr, hw]
              rw [hslice, integral_indicator (measurableSet_le (continuous_norm.measurable.pow_const 2) measurable_const),
                setIntegral_const, smul_eq_mul, Measure.real_def]
              have hv : (volume {w : ℂ | ‖w‖ ^ 2 ≤ r ^ 2}).toReal ≤ Real.pi * r ^ 2 := by
                have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdisk_le r)
                rw [ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le (sq_nonneg r))] at h2
                exact h2
              calc (volume {w : ℂ | ‖w‖ ^ 2 ≤ r ^ 2}).toReal * r⁻¹
                  ≤ (Real.pi * r ^ 2) * r⁻¹ := mul_le_mul_of_nonneg_right hv (inv_nonneg.mpr hr.1.le)
                _ = Real.pi * r := by field_simp [hr.1.ne']
            · have hrnm : r ∉ Ioc 0 (eps0 * R') := hr
              rw [indicator_of_notMem hrnm]
              have hslice : (fun w : ℂ => ‖S.indicator (fun p : ℝ × ℂ => (p.1)⁻¹) (r, w)‖) = fun _ => 0 := by
                ext w; rw [indicator_of_notMem (by intro h; exact hr ⟨h.1, h.2.1⟩), norm_zero]
              rw [hslice, integral_zero]
        exact ((integrable_indicator_iff hmeas_S).mp hS_int).mono_set hsub
      have heq : (omegaSet R').indicator (fun q : ℝ × ℂ => L * (q.1)⁻¹) =
          fun q => L * (omegaSet R').indicator (fun q : ℝ × ℂ => (q.1)⁻¹) q := by
        ext q; by_cases h : q ∈ omegaSet R' <;> simp [indicator, h]
      rw [heq]; exact h1.const_mul L
    have hB_int : Integrable B volume := (hB1_int.add hB2_int).add hB3_int
    have hB_comp_int : Integrable (fun p : ℝ × ℂ => B (embedMap p)) volume := by
      let e : (ℝ × ℂ) ≃ₗ[ℝ] (ℝ × ℂ) := LinearEquiv.ofBijective embedMap embedMap_bijective
      exact integrable_comp_linearEquiv_rc e hB_int
    -- Integrate `hpt` and evaluate the 3 terms!
    have hnorm_int : ‖∫ p : ℝ × ℂ, (stepFn p - (embedMap ⁻¹' (omegaSet R')).indicator
        (fun p => omegaGrossen μ k (embedMap p)) p)‖ ≤ ∫ p : ℝ × ℂ, B (embedMap p) :=
      (norm_integral_le_integral_norm _).trans
        (integral_mono (hstep_int.sub hind_int).norm hB_comp_int hpt)
    rw [integral_comp_embedMap B, smul_eq_mul] at hnorm_int
    have hB_le : ∫ q : ℝ × ℂ, B q ≤
        (2 * (27000 * Real.pi) + 2 * (Real.pi * 96 ^ 3) + L * ((Real.pi / 2) * eps0 ^ 2)) * R' ^ 2 := by
      have hB12_int : Integrable (fun q : ℝ × ℂ =>
          (weberShellSet R').indicator (fun _ => (2 : ℝ)) q +
          S_small.indicator (fun _ => (2 : ℝ)) q) volume := hB1_int.add hB2_int
      have hsplit : ∫ q : ℝ × ℂ, B q =
          (∫ q : ℝ × ℂ, (weberShellSet R').indicator (fun _ => (2 : ℝ)) q) +
          (∫ q : ℝ × ℂ, S_small.indicator (fun _ => (2 : ℝ)) q) +
          (∫ q : ℝ × ℂ, (omegaSet R').indicator (fun q => L * (q.1)⁻¹) q) := by
        change ∫ q : ℝ × ℂ, ((weberShellSet R').indicator (fun _ => (2 : ℝ)) q +
            S_small.indicator (fun _ => (2 : ℝ)) q) +
            (omegaSet R').indicator (fun q => L * (q.1)⁻¹) q = _
        rw [integral_add hB12_int hB3_int, integral_add hB1_int hB2_int]
      rw [hsplit, integral_indicator hmeas_shell, integral_indicator hmeas_small,
        integral_indicator (measurableSet_omegaSet R'), setIntegral_const, setIntegral_const,
        smul_eq_mul, smul_eq_mul, Measure.real_def, Measure.real_def, integral_const_mul]
      have ht1 : (volume (weberShellSet R')).toReal * 2 ≤ 2 * (27000 * Real.pi) * R' ^ 2 := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (volume_weberShellSet_le hsmall)
        rw [ENNReal.toReal_ofReal (by positivity)] at h1
        linarith
      have ht2 : (volume S_small).toReal * 2 ≤ 2 * (Real.pi * 96 ^ 3) * R' ^ 2 := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (volume_omegaSet_small_le R')
        rw [ENNReal.toReal_ofReal (by positivity)] at h1
        have hR'2 : (1 : ℝ) ≤ R' ^ 2 := by nlinarith
        nlinarith [Real.pi_pos]
      have ht3 : L * ∫ q in omegaSet R', (q.1)⁻¹ ≤ L * ((Real.pi / 2) * eps0 ^ 2) * R' ^ 2 := by
        have h1 := integral_inv_fst_omegaSet_le hR'_pos
        nlinarith
      linarith
    have hR'2_le : R' ^ 2 ≤ R ^ 2 := by
      have h1 : R' ≤ R := div_le_self hR_pos.le (by exact_mod_cast hM)
      exact pow_le_pow_left₀ hR'_pos.le h1 2
    calc ‖∫ p : ℝ × ℂ, (stepFn p - (embedMap ⁻¹' (omegaSet R')).indicator
            (fun p => omegaGrossen μ k (embedMap p)) p)‖
        ≤ (Real.sqrt 27)⁻¹ * ∫ q : ℝ × ℂ, B q := hnorm_int
      _ ≤ (Real.sqrt 27)⁻¹ *
          ((2 * (27000 * Real.pi) + 2 * (Real.pi * 96 ^ 3) + L * ((Real.pi / 2) * eps0 ^ 2)) * R' ^ 2) := by
            gcongr
      _ ≤ C_large * R' ^ 2 := by
            unfold C_large
            have : 0 ≤ R' ^ 2 := sq_nonneg R'
            nlinarith
      _ ≤ C_large * R ^ 2 := mul_le_mul_of_nonneg_left hR'2_le (by positivity)
      _ = C_large * X ^ ((2 : ℝ) / 3) := by rw [hR2]
      _ ≤ max C_large C_small * X ^ ((2 : ℝ) / 3) := by gcongr; exact le_max_left _ _

theorem sum_omegaGrossen_congr_sub_integral (M : ℕ) (hM : 1 ≤ M) (r : CubicInt) (μ : ℝ) (k : ℤ) :
    ∃ C > 0, ∀ X ≥ 1,
      ‖(∑ z ∈ (fundDomainFinset X).filter (fun z => cubicCongr M z r),
          omegaGrossen μ k (embedMap (toRC z))) -
        (((Real.sqrt 27 * (M : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) *
          ∫ p in omegaSet (X ^ ((1 : ℝ) / 3)), omegaGrossen μ k p‖ ≤
      C * X ^ ((2 : ℝ) / 3) :=
  ⟨omegaGrossenCongrConst M μ k, omegaGrossenCongrConst_pos M μ k,
    sum_omegaGrossen_congr_sub_integral_explicit M hM r μ k⟩

/-! ## Section 5: Corollaries (Ray-Class Count & Ray-Grossencharacter Partial Sums) -/

/-- **Ray-Class Lattice Count** in `fundDomainFinset X`:
    `#{z ∈ fundDomainFinset X : z ≡ r (mod M)} = (γ₀ / M^3) * X + O(X^(2/3))`. -/
theorem card_fundDomainFinset_congr (M : ℕ) (hM : 1 ≤ M) (r : CubicInt) :
    ∃ C > 0, ∀ X ≥ 1,
      |(((fundDomainFinset X).filter (fun z => cubicCongr M z r)).card : ℝ) -
        (gamma0 / (M : ℝ) ^ 3) * X| ≤ C * X ^ ((2 : ℝ) / 3) := by
  obtain ⟨C, hCpos, hbound⟩ := sum_omegaGrossen_congr_sub_integral M hM r 0 0
  refine ⟨C, hCpos, fun X hX => ?_⟩
  have hspec := hbound X hX
  have h1 : ∀ z : CubicInt, omegaGrossen 0 0 (embedMap (toRC z)) = 1 := fun _ => by
    unfold omegaGrossen; simp
  have hR_pos : 0 < X ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
  have hR3 : (X ^ ((1 : ℝ) / 3)) ^ 3 = X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ X)]; norm_num
  have hint : ∫ p in omegaSet (X ^ ((1 : ℝ) / 3)), omegaGrossen 0 0 p =
      ((Real.sqrt 27 * gamma0 * X : ℝ) : ℂ) := by
    have hfun : (fun p : ℝ × ℂ => omegaGrossen 0 0 p) = fun _ => (1 : ℂ) := by
      ext p; unfold omegaGrossen; simp
    have hlog_pos : 0 < Real.log eps0 := Real.log_pos eps0_gt_one
    have hs27 : 0 < Real.sqrt 27 := Real.sqrt_pos.mpr (by norm_num)
    have hvol_eq : Real.pi * Real.log eps0 * X = Real.sqrt 27 * gamma0 * X := by
      unfold gamma0; field_simp [hs27.ne']
    rw [hfun, setIntegral_const, Measure.real_def, volume_omegaSet hR_pos,
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg Real.pi_pos.le hlog_pos.le) (pow_pos hR_pos 3).le),
      hR3, hvol_eq, Complex.real_smul, mul_one]
  simp_rw [h1] at hspec
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hint] at hspec
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hs27 : 0 < Real.sqrt 27 := Real.sqrt_pos.mpr (by norm_num)
  have hmain : (((Real.sqrt 27 * (M : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) * ((Real.sqrt 27 * gamma0 * X : ℝ) : ℂ) =
      (((gamma0 / (M : ℝ) ^ 3) * X : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp [hs27.ne', (pow_pos hMpos 3).ne']
  rw [hmain, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hspec
  exact hspec

/-- On `fundDomainFinset X`, `rayGrossenchar χ j k z = χ.val z * omegaGrossen (j + thetaOf χ) k (embedMap (toRC z))`. -/
lemma rayGrossenchar_eq_on_fundDomain {M : ℕ} (χ : RayChar M) (j k : ℤ) {X : ℝ} {z : CubicInt}
    (hz : z ∈ fundDomainFinset X) :
    rayGrossenchar χ j k z =
      χ.val z * omegaGrossen ((j : ℝ) + thetaOf χ) k (embedMap (toRC z)) := by
  have hmem := mem_fundDomainFinset.mp hz
  have hpos : 0 < sigmaReal z := hmem.1.1
  have hz0 : z ≠ 0 := by intro h; subst h; simp at hpos
  unfold rayGrossenchar grossencharReal omegaGrossen
  rw [embedMap_toRC]
  simp only [hz0, ↓reduceIte, hpos, one_mul, sigma1NormSq_eq_norm_sq]
  have hδ : (if deltaOf χ = true then (1 : ℂ) else 1) = 1 := by cases deltaOf χ <;> rfl
  rw [hδ, one_mul]

/-- **Main Partial-Sum Bound for Nontrivial Ray-Class Grossencharacters**:
    For every `M ≥ 1`, `χ : RayChar M`, `(j, k) : ℤ × ℤ` with `χ.isNontrivial ∨ (j, k) ≠ (0, 0)`,
    `‖∑_{z ∈ fundDomainFinset X} rayGrossenchar χ j k z‖ ≤ C * X^(2/3)` for all `X ≥ 1`. -/
theorem sum_rayGrossenchar_bound_explicit {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M) (j k : ℤ)
    (hnt : χ.isNontrivial ∨ (j, k) ≠ (0, 0)) :
    ∀ X ≥ 1,
      ‖∑ z ∈ fundDomainFinset X, rayGrossenchar χ j k z‖ ≤
        ((cubicUnitResidues M).card : ℝ) * omegaGrossenCongrConst M ((j : ℝ) + thetaOf χ) k *
          X ^ ((2 : ℝ) / 3) := by
  set μ : ℝ := (j : ℝ) + thetaOf χ
  intro X hX
  have hpart :
      ∑ z ∈ fundDomainFinset X, rayGrossenchar χ j k z =
      ∑ r ∈ cubicUnitResidues M, χ.val r *
        ∑ z ∈ (fundDomainFinset X).filter (fun z => cubicCongr M z r),
          omegaGrossen μ k (embedMap (toRC z)) := by
    have hrew : ∑ z ∈ fundDomainFinset X, rayGrossenchar χ j k z =
        ∑ z ∈ (fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M),
          χ.val z * omegaGrossen μ k (embedMap (toRC z)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (fundDomainFinset X) (fun z => Nat.Coprime z.norm.natAbs M)]
      have hzero : ∑ z ∈ (fundDomainFinset X).filter (fun z => ¬ Nat.Coprime z.norm.natAbs M),
          rayGrossenchar χ j k z = 0 := by
        refine Finset.sum_eq_zero (fun z hz => ?_)
        unfold rayGrossenchar
        rw [χ.eq_zero_of_not_coprime z (Finset.mem_filter.mp hz).2, zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl (fun z hz => rayGrossenchar_eq_on_fundDomain χ j k (Finset.mem_filter.mp hz).1)
    rw [hrew]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M))
      (t := cubicUnitResidues M) (g := cubicMod M)
      (fun z hz => by
        refine Finset.mem_filter.mpr ⟨cubicMod_mem_cubicResidueFinset hM z, ?_⟩
        exact (coprime_norm_of_cubicCongr (cubicCongr_cubicMod z)).mp (Finset.mem_filter.mp hz).2)
      (fun z => χ.val z * omegaGrossen μ k (embedMap (toRC z)))
    rw [← hfib]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hset : ((fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M)).filter (fun z => cubicMod M z = r) =
        (fundDomainFinset X).filter (fun z => cubicCongr M z r) := by
      ext z
      simp only [Finset.mem_filter, and_assoc]
      constructor
      · rintro ⟨hzf, _, hmod⟩
        exact ⟨hzf, hmod ▸ cubicCongr_cubicMod z⟩
      · rintro ⟨hzf, hcongr⟩
        have hcop : Nat.Coprime z.norm.natAbs M :=
          (coprime_norm_of_cubicCongr hcongr).mpr (Finset.mem_filter.mp hr).2
        have hmod : cubicMod M z = r :=
          cubicMod_eq_of_cubicCongr (cubicMod_mem_cubicResidueFinset hM z)
            (Finset.mem_filter.mp hr).1 (cubicCongr_trans (cubicCongr_symm (cubicCongr_cubicMod z)) hcongr)
        exact ⟨hzf, hcop, hmod⟩
    rw [hset, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    rw [χ.periodic z r (Finset.mem_filter.mp hz).2]
  rw [hpart]
  set I_main : ℂ := (((Real.sqrt 27 * (M : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) *
    ∫ p in omegaSet (X ^ ((1 : ℝ) / 3)), omegaGrossen μ k p
  have hmain_zero : ∑ r ∈ cubicUnitResidues M, χ.val r * I_main = 0 := by
    rw [← Finset.sum_mul]
    rcases hnt with hχ | hjk
    · rw [sum_cubicUnitResidues_eq_zero hM hχ, zero_mul]
    · by_cases hχ : χ.isNontrivial
      · rw [sum_cubicUnitResidues_eq_zero hM hχ, zero_mul]
      · have hfu : χ.val CubicInt.fundUnit = 1 := by
          have hmem : cubicMod M CubicInt.fundUnit ∈ cubicUnitResidues M := by
            refine Finset.mem_filter.mpr ⟨cubicMod_mem_cubicResidueFinset hM _, ?_⟩
            rw [← coprime_norm_of_cubicCongr (cubicCongr_cubicMod _)]
            have : CubicInt.fundUnit.norm.natAbs = 1 := by unfold CubicInt.fundUnit CubicInt.norm; decide
            simp [this]
          have heq1 : χ.val (cubicMod M CubicInt.fundUnit) = 1 := by
            by_contra hne; exact hχ ⟨cubicMod M CubicInt.fundUnit, hmem, hne⟩
          rw [χ.periodic CubicInt.fundUnit (cubicMod M CubicInt.fundUnit) (cubicCongr_cubicMod _), heq1]
        have hth : thetaOf χ = 0 := by
          unfold thetaOf; rw [hfu, Complex.arg_one]; simp
        have hμ : μ = (j : ℝ) := by unfold μ; rw [hth, add_zero]
        have hR_pos : 0 < X ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
        have hI0 : I_main = 0 := by
          unfold I_main; rw [hμ, integral_omegaGrossen_eq_zero hjk hR_pos, mul_zero]
        rw [hI0, mul_zero]
  have hdiff :
      ∑ r ∈ cubicUnitResidues M, χ.val r *
        ∑ z ∈ (fundDomainFinset X).filter (fun z => cubicCongr M z r),
          omegaGrossen μ k (embedMap (toRC z)) =
      ∑ r ∈ (cubicUnitResidues M).attach, χ.val r.1 *
        ((∑ z ∈ (fundDomainFinset X).filter (fun z => cubicCongr M z r.1),
            omegaGrossen μ k (embedMap (toRC z))) - I_main) := by
    have h1 : ∑ r ∈ cubicUnitResidues M, χ.val r *
        ((∑ z ∈ (fundDomainFinset X).filter (fun z => cubicCongr M z r),
            omegaGrossen μ k (embedMap (toRC z))) - I_main) =
        (∑ r ∈ cubicUnitResidues M, χ.val r *
          ∑ z ∈ (fundDomainFinset X).filter (fun z => cubicCongr M z r),
            omegaGrossen μ k (embedMap (toRC z))) -
        ∑ r ∈ cubicUnitResidues M, χ.val r * I_main := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hmain_zero, sub_zero] at h1
    rw [← h1, ← Finset.sum_attach (cubicUnitResidues M)]
  rw [hdiff]
  calc ‖∑ r ∈ (cubicUnitResidues M).attach, χ.val r.1 *
          ((∑ z ∈ (fundDomainFinset X).filter (fun z => cubicCongr M z r.1),
              omegaGrossen μ k (embedMap (toRC z))) - I_main)‖
      ≤ ∑ r ∈ (cubicUnitResidues M).attach,
          ‖χ.val r.1 * ((∑ z ∈ (fundDomainFinset X).filter (fun z => cubicCongr M z r.1),
              omegaGrossen μ k (embedMap (toRC z))) - I_main)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ (cubicUnitResidues M).attach,
          omegaGrossenCongrConst M μ k * X ^ ((2 : ℝ) / 3) := by
          refine Finset.sum_le_sum (fun r _ => ?_)
          rw [norm_mul, χ.norm_eq_one_of_coprime r.1 (Finset.mem_filter.mp r.2).2, one_mul]
          exact sum_omegaGrossen_congr_sub_integral_explicit M hM r.1 μ k X hX
    _ = ((cubicUnitResidues M).card : ℝ) * omegaGrossenCongrConst M μ k * X ^ ((2 : ℝ) / 3) := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_assoc]

theorem sum_rayGrossenchar_bound {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M) (j k : ℤ)
    (hnt : χ.isNontrivial ∨ (j, k) ≠ (0, 0)) :
    ∃ C > 0, ∀ X ≥ 1,
      ‖∑ z ∈ fundDomainFinset X, rayGrossenchar χ j k z‖ ≤ C * X ^ ((2 : ℝ) / 3) := by
  refine ⟨((cubicUnitResidues M).card : ℝ) * omegaGrossenCongrConst M ((j : ℝ) + thetaOf χ) k + 1,
    by have := omegaGrossenCongrConst_pos M ((j : ℝ) + thetaOf χ) k; positivity,
    fun X hX => ?_⟩
  have h0 := sum_rayGrossenchar_bound_explicit hM χ j k hnt X hX
  have hXnn : 0 ≤ X ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
  nlinarith

private lemma sum_rayGrossenchar_trivial_eq {M : ℕ} (hM : 1 ≤ M) (X : ℝ) :
    ∑ z ∈ fundDomainFinset X, rayGrossenchar (RayChar.trivial M) 0 0 z =
    ∑ r ∈ cubicUnitResidues M,
      ((((fundDomainFinset X).filter (fun z => cubicCongr M z r)).card : ℝ) : ℂ) := by
  have hval_fu : (RayChar.trivial M).val CubicInt.fundUnit = 1 := by
    have hfu : CubicInt.fundUnit.norm.natAbs = 1 := by unfold CubicInt.fundUnit CubicInt.norm; norm_num
    have hcop : Nat.Coprime CubicInt.fundUnit.norm.natAbs M := by rw [hfu]; exact Nat.coprime_one_left M
    unfold RayChar.trivial; dsimp only; split_ifs; rfl
  have hth : thetaOf (RayChar.trivial M) = 0 := by
    unfold thetaOf; rw [hval_fu, Complex.arg_one]; simp
  have hrew : ∑ z ∈ fundDomainFinset X, rayGrossenchar (RayChar.trivial M) 0 0 z =
      ∑ z ∈ (fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M), (1 : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (fundDomainFinset X) (fun z => Nat.Coprime z.norm.natAbs M)]
    have hzero : ∑ z ∈ (fundDomainFinset X).filter (fun z => ¬ Nat.Coprime z.norm.natAbs M),
        rayGrossenchar (RayChar.trivial M) 0 0 z = 0 := by
      refine Finset.sum_eq_zero (fun z hz => ?_)
      unfold rayGrossenchar
      rw [(RayChar.trivial M).eq_zero_of_not_coprime z (Finset.mem_filter.mp hz).2, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    rw [rayGrossenchar_eq_on_fundDomain (RayChar.trivial M) 0 0 (Finset.mem_filter.mp hz).1]
    have h1 : (RayChar.trivial M).val z = 1 := by
      have hcop : Nat.Coprime z.norm.natAbs M := (Finset.mem_filter.mp hz).2
      unfold RayChar.trivial; dsimp only; split_ifs; rfl
    have h2 : omegaGrossen ((0 : ℤ) + thetaOf (RayChar.trivial M)) 0 (embedMap (toRC z)) = 1 := by
      rw [hth]; unfold omegaGrossen; simp
    rw [h1, h2, one_mul]
  rw [hrew]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M))
    (t := cubicUnitResidues M) (g := cubicMod M)
    (fun z hz => by
      refine Finset.mem_filter.mpr ⟨cubicMod_mem_cubicResidueFinset hM z, ?_⟩
      exact (coprime_norm_of_cubicCongr (cubicCongr_cubicMod z)).mp (Finset.mem_filter.mp hz).2)
    (fun _ => (1 : ℂ))
  rw [← hfib]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hset : ((fundDomainFinset X).filter (fun z => Nat.Coprime z.norm.natAbs M)).filter (fun z => cubicMod M z = r) =
      (fundDomainFinset X).filter (fun z => cubicCongr M z r) := by
    ext z
    simp only [Finset.mem_filter, and_assoc]
    constructor
    · rintro ⟨hzf, _, hmod⟩; exact ⟨hzf, hmod ▸ cubicCongr_cubicMod z⟩
    · rintro ⟨hzf, hcongr⟩
      have hcop : Nat.Coprime z.norm.natAbs M :=
        (coprime_norm_of_cubicCongr hcongr).mpr (Finset.mem_filter.mp hr).2
      have hmod : cubicMod M z = r :=
        cubicMod_eq_of_cubicCongr (cubicMod_mem_cubicResidueFinset hM z)
          (Finset.mem_filter.mp hr).1 (cubicCongr_trans (cubicCongr_symm (cubicCongr_cubicMod z)) hcongr)
      exact ⟨hzf, hcop, hmod⟩
  rw [hset, Finset.sum_const, nsmul_eq_mul, mul_one, Complex.ofReal_natCast]


private lemma sum_card_sub_const_le {α : Type*} (s : Finset α) (f : α → ℝ) (a : ℝ)
    (C : ∀ x ∈ s, ℝ) (hC : ∀ x (hx : x ∈ s), |f x - a| ≤ C x hx) :
    ‖(∑ x ∈ s, (f x : ℂ)) - (((s.card : ℝ) * a : ℝ) : ℂ)‖ ≤
      ∑ x ∈ s.attach, C x.1 x.2 := by
  have hmain : (((s.card : ℝ) * a : ℝ) : ℂ) = ∑ _x ∈ s, (a : ℂ) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  rw [hmain, ← Finset.sum_sub_distrib, ← Finset.sum_attach s (fun x => (f x : ℂ) - (a : ℂ))]
  calc ‖∑ x ∈ s.attach, ((f x.1 : ℂ) - (a : ℂ))‖
      ≤ ∑ x ∈ s.attach, ‖(f x.1 : ℂ) - (a : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ s.attach, C x.1 x.2 := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact hC x.1 x.2

/-- **Principal Character Main Term** for `rayGrossenchar (RayChar.trivial M) 0 0`. -/
theorem sum_rayGrossenchar_trivial_main {M : ℕ} (hM : 1 ≤ M) :
    ∃ C > 0, ∀ X ≥ 1,
      ‖(∑ z ∈ fundDomainFinset X, rayGrossenchar (RayChar.trivial M) 0 0 z) -
        (((((cubicUnitResidues M).card : ℝ) / (M : ℝ) ^ 3) * gamma0 * X : ℝ) : ℂ)‖ ≤
      C * X ^ ((2 : ℝ) / 3) := by
  have hCr : ∀ r ∈ cubicUnitResidues M, ∃ C_r > 0, ∀ X ≥ 1,
      |(((fundDomainFinset X).filter (fun z => cubicCongr M z r)).card : ℝ) -
        (gamma0 / (M : ℝ) ^ 3) * X| ≤ C_r * X ^ ((2 : ℝ) / 3) :=
    fun r _ => card_fundDomainFinset_congr M hM r
  choose Cf hCf_pos hCf_bnd using hCr
  have hS_nn : 0 ≤ ∑ r ∈ (cubicUnitResidues M).attach, Cf r.1 r.2 :=
    Finset.sum_nonneg (fun r _ => (hCf_pos r.1 r.2).le)
  refine ⟨(∑ r ∈ (cubicUnitResidues M).attach, Cf r.1 r.2) + 1, add_pos_of_nonneg_of_pos hS_nn one_pos, ?_⟩
  intro X hX
  rw [sum_rayGrossenchar_trivial_eq hM X]
  have heq : ((((cubicUnitResidues M).card : ℝ) / (M : ℝ) ^ 3) * gamma0 * X : ℝ) =
      ((cubicUnitResidues M).card : ℝ) * ((gamma0 / (M : ℝ) ^ 3) * X) := by ring
  rw [heq]
  have h1 := sum_card_sub_const_le (cubicUnitResidues M)
    (fun r => (((fundDomainFinset X).filter (fun z => cubicCongr M z r)).card : ℝ))
    ((gamma0 / (M : ℝ) ^ 3) * X)
    (fun r hr => Cf r hr * X ^ ((2 : ℝ) / 3))
    (fun r hr => hCf_bnd r hr X hX)
  rw [← Finset.sum_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg (by linarith) _))

end HeathBrown2001
