import Conjectures.Erdos.P269.Part10
noncomputable section
/- Inlined local module QuantLogNormalizedJetEstimates. -/
section


/-! Explicit entire and divided-defect bounds for normalized interpolation entries. -/

namespace Erdos269Proof

open Polynomial Finset

noncomputable def quantLogFixedLogMass {n : ℕ} (alpha : Fin n → ℚ) : ℝ :=
  ∑ i, ‖quantLogFixedLogs alpha i‖

theorem quantLogFixedLogMass_nonneg {n : ℕ} (alpha : Fin n → ℚ) :
    0 ≤ quantLogFixedLogMass alpha := by
  unfold quantLogFixedLogMass
  positivity

private theorem quantLogPivot_norm_ge_one {a : ℤ} (ha : a ≠ 0) : 1 ≤ ‖(a : ℂ)‖ := by
  rw [Complex.norm_intCast]
  have h : (1 : ℝ) ≤ (a.natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr ha
  simpa only [Nat.cast_natAbs, Int.cast_abs] using h

private theorem quantLogPivot_ratio_le {x a : ℤ} (ha : a ≠ 0)
    (h : |(x : ℝ)| ≤ |(a : ℝ)|) : ‖(x : ℂ) / (a : ℂ)‖ ≤ 1 := by
  rw [norm_div, div_le_one (lt_of_lt_of_le zero_lt_one (quantLogPivot_norm_ge_one ha))]
  simpa only [Complex.norm_intCast] using h

theorem quantLogToricJet_norm_le {n L J : ℕ}
    (a : Fin n → ℤ) (pivot : Fin n) (hap : a pivot ≠ 0)
    (hpivot : ∀ i, |(a i : ℝ)| ≤ |(a pivot : ℝ)|)
    (ell nu : Fin n → ℕ) (hell : ∀ i, ell i ≤ L)
    (horder : ∑ i ∈ univ.erase pivot, nu i ≤ J) :
    ‖(quantLogToricJetFactor a pivot ell nu : ℂ)‖ ≤ (1 + 2 * (L : ℝ)) ^ J := by
  have hfactor (i : Fin n) :
      ‖(ell i : ℂ) - (ell pivot : ℂ) * (a i : ℂ) / (a pivot : ℂ)‖ ≤ 1 + 2 * (L : ℝ) := by
    have h₁ : (ell i : ℝ) ≤ L := by exact_mod_cast hell i
    have h₂ : (ell pivot : ℝ) ≤ L := by exact_mod_cast hell pivot
    rw [mul_div_assoc]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have h := mul_le_mul h₂ (quantLogPivot_ratio_le hap (hpivot i)) (norm_nonneg _) (Nat.cast_nonneg _)
    linarith
  unfold quantLogToricJetFactor
  push_cast
  rw [norm_prod]
  simp_rw [norm_pow]
  calc
    _ ≤ ∏ i ∈ univ.erase pivot, (1 + 2 * (L : ℝ)) ^ nu i :=
      Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _)
        (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hfactor i) _)
    _ = (1 + 2 * (L : ℝ)) ^ (∑ i ∈ univ.erase pivot, nu i) := by rw [prod_pow_eq_pow_sum]
    _ ≤ _ := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]) horder

theorem quantLogFixedDefect_div_pivot_norm {n : ℕ} (alpha : Fin n → ℚ)
    (a : Fin n → ℤ) (pivot : Fin n) (hap : a pivot ≠ 0)
    (hpivot : ∀ i, |(a i : ℝ)| ≤ |(a pivot : ℝ)|) :
    ‖quantLogFixedDefect alpha a / (a pivot : ℂ)‖ ≤ quantLogFixedLogMass alpha := by
  unfold quantLogFixedDefect quantLogFixedLogMass
  rw [Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [show (a i : ℂ) * quantLogFixedLogs alpha i / (a pivot : ℂ) =
      ((a i : ℂ) / (a pivot : ℂ)) * quantLogFixedLogs alpha i by ring, norm_mul]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (quantLogPivot_ratio_le hap (hpivot i)) (norm_nonneg _)

theorem quantLogFixedLogWeight_norm {n L : ℕ} (alpha : Fin n → ℚ) (ell : Fin n → ℕ)
    (hell : ∀ i, ell i ≤ L) :
    ‖∑ i, (ell i : ℂ) * quantLogFixedLogs alpha i‖ ≤ (L : ℝ) * quantLogFixedLogMass alpha := by
  unfold quantLogFixedLogMass
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hell i) (norm_nonneg _)

theorem quantLogProjectedLogWeight_norm {n L : ℕ} (alpha : Fin n → ℚ)
    (a : Fin n → ℤ) (pivot : Fin n) (hap : a pivot ≠ 0)
    (hpivot : ∀ i, |(a i : ℝ)| ≤ |(a pivot : ℝ)|)
    (ell : Fin n → ℕ) (hell : ∀ i, ell i ≤ L) :
    ‖∑ i, (ell i : ℂ) * logHyperplaneProjection (quantLogFixedLogs alpha) a pivot i‖ ≤
      2 * (L : ℝ) * quantLogFixedLogMass alpha := by
  rw [quantLog_projected_ell_pairing]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_natCast]
  have h₁ := quantLogFixedLogWeight_norm alpha ell hell
  have h₂ := mul_le_mul (show (ell pivot : ℝ) ≤ L by exact_mod_cast hell pivot)
    (quantLogFixedDefect_div_pivot_norm alpha a pivot hap hpivot)
    (norm_nonneg _) (Nat.cast_nonneg _)
  simp only [quantLogFixedDefect] at h₂
  linarith

noncomputable def quantLogAdditiveJetGrowth (H k s : ℕ) : ℝ :=
  (k : ℝ) * (1 + Real.log (1 + (2 * (s : ℝ) + 1) / H)) + 2 * (s : ℝ) + 1

private theorem quantLogAdditiveJet_norm {H : ℕ} (hH : 0 < H) (k m s : ℕ)
    {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖((taylor ((s : ℂ) * z)) (quantLogAdditivePolynomial H k)).coeff m‖ ≤
      Real.exp (quantLogAdditiveJetGrowth H k s) := by
  have hsz : ‖(s : ℂ) * z‖ ≤ 2 * (s : ℝ) := by
    rw [norm_mul, Complex.norm_natCast, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)
  simpa only [quantLogAdditiveJetGrowth, add_assoc] using
    quantLogAdditivePolynomial_taylor_coeff_bound hH k m hsz

theorem quantLogJetCorrected_norm_le {n H L J : ℕ} (hH : 0 < H)
    (alpha : Fin n → ℚ) (a : Fin n → ℤ) (pivot : Fin n) (hap : a pivot ≠ 0)
    (hpivot : ∀ i, |(a i : ℝ)| ≤ |(a pivot : ℝ)|)
    (k m s : ℕ) (ell nu : Fin n → ℕ) (hell : ∀ i, ell i ≤ L)
    (horder : ∑ i ∈ univ.erase pivot, nu i ≤ J) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖quantLogJetCorrected alpha a pivot H k m s ell nu z‖ ≤
      Real.exp (quantLogAdditiveJetGrowth H k s) * (1 + 2 * (L : ℝ)) ^ J *
        Real.exp (4 * (s : ℝ) * L * quantLogFixedLogMass alpha) := by
  unfold quantLogJetCorrected quantLogJetEntire
  simp only [norm_mul]
  have he := quantLogProjectedLogWeight_norm alpha a pivot hap hpivot ell hell
  have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
  have he' : ‖(s : ℂ) * z * ∑ i, (ell i : ℂ) *
        logHyperplaneProjection (quantLogFixedLogs alpha) a pivot i‖ ≤
        4 * (s : ℝ) * L * quantLogFixedLogMass alpha := by
    simp only [norm_mul, Complex.norm_natCast]
    calc
      _ ≤ ((s : ℝ) * 2) * (2 * L * quantLogFixedLogMass alpha) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hz hs) he (norm_nonneg _) (by positivity)
      _ = _ := by ring
  apply mul_le_mul
  · exact mul_le_mul (quantLogAdditiveJet_norm hH k m s hz)
      (quantLogToricJet_norm_le a pivot hap hpivot ell nu hell horder) (norm_nonneg _) (Real.exp_nonneg _)
  · exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr he')
  · exact norm_nonneg _
  · positivity

noncomputable def quantLogJetDefectQuotient {n : ℕ} (alpha : Fin n → ℚ)
    (a : Fin n → ℤ) (pivot : Fin n) (H k m s : ℕ) (ell nu : Fin n → ℕ) : ℂ :=
  ((quantLogJetArithmetic alpha a pivot H k m s ell nu : ℂ) -
    quantLogJetCorrected alpha a pivot H k m s ell nu 1) / quantLogFixedDefect alpha a

theorem quantLogJet_defect_exact {n : ℕ} (alpha : Fin n → ℚ)
    (a : Fin n → ℤ) (pivot : Fin n) (H k m s : ℕ) (ell nu : Fin n → ℕ)
    (hLambda : quantLogFixedDefect alpha a ≠ 0) :
    (quantLogJetArithmetic alpha a pivot H k m s ell nu : ℂ) =
      quantLogJetCorrected alpha a pivot H k m s ell nu 1 +
        quantLogFixedDefect alpha a * quantLogJetDefectQuotient alpha a pivot H k m s ell nu := by
  unfold quantLogJetDefectQuotient
  field_simp
  ring

private theorem quantLog_exp_sub_one_norm_le (u : ℂ) :
    ‖Complex.exp u - 1‖ ≤ ‖u‖ * Real.exp ‖u‖ := by
  simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp u 1

theorem quantLogJetDefectQuotient_norm_le {n H L J : ℕ} (hH : 0 < H)
    (alpha : Fin n → ℚ) (ha : ∀ i, 0 < alpha i) (a : Fin n → ℤ)
    (pivot : Fin n) (hap : a pivot ≠ 0) (hLambda : quantLogFixedDefect alpha a ≠ 0)
    (hpivot : ∀ i, |(a i : ℝ)| ≤ |(a pivot : ℝ)|)
    (k m s : ℕ) (ell nu : Fin n → ℕ) (hell : ∀ i, ell i ≤ L)
    (horder : ∑ i ∈ univ.erase pivot, nu i ≤ J) :
    ‖quantLogJetDefectQuotient alpha a pivot H k m s ell nu‖ ≤
      Real.exp (quantLogAdditiveJetGrowth H k s) * (1 + 2 * (L : ℝ)) ^ J *
        ((s : ℝ) * L * Real.exp (2 * (s : ℝ) * L * quantLogFixedLogMass alpha)) := by
  let A := ((taylor (s : ℂ)) (quantLogAdditivePolynomial H k)).coeff m *
    (quantLogToricJetFactor a pivot ell nu : ℂ)
  let u := (s : ℂ) * ∑ i, (ell i : ℂ) * quantLogFixedLogs alpha i
  let q := (s : ℂ) * (ell pivot : ℂ) / (a pivot : ℂ)
  let v := q * quantLogFixedDefect alpha a
  have hfactor : quantLogJetDefectQuotient alpha a pivot H k m s ell nu =
      A * Complex.exp u * (1 - Complex.exp (-v)) / quantLogFixedDefect alpha a := by
    unfold quantLogJetDefectQuotient
    rw [quantLogJetArithmetic_eq_entire_one alpha ha]
    simp only [quantLogJetCorrected, quantLogJetEntire, mul_one, quantLog_projected_ell_pairing]
    have he : (s : ℂ) * ((∑ i, (ell i : ℂ) * quantLogFixedLogs alpha i) -
        (ell pivot : ℂ) * ((∑ j, (a j : ℂ) * quantLogFixedLogs alpha j) / (a pivot : ℂ))) =
        u + -v := by dsimp [u, v, q, quantLogFixedDefect]; ring
    rw [he, Complex.exp_add]
    dsimp only [A]
    ring
  have hq : ‖q‖ ≤ (s : ℝ) * L := by
    dsimp [q]
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    exact (div_le_self (by positivity) (quantLogPivot_norm_ge_one hap)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hell pivot) (Nat.cast_nonneg _))
  have hu : ‖u‖ ≤ (s : ℝ) * L * quantLogFixedLogMass alpha := by
    dsimp [u]
    rw [norm_mul, Complex.norm_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_left (quantLogFixedLogWeight_norm alpha ell hell) (Nat.cast_nonneg _)
  have hv : ‖v‖ ≤ (s : ℝ) * L * quantLogFixedLogMass alpha := by
    have he : v = (s : ℂ) * (ell pivot : ℂ) *
        (quantLogFixedDefect alpha a / (a pivot : ℂ)) := by dsimp [v, q]; ring
    rw [he, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hell pivot) (Nat.cast_nonneg _))
      (quantLogFixedDefect_div_pivot_norm alpha a pivot hap hpivot) (norm_nonneg _) (by positivity)
  have hA : ‖A‖ ≤ Real.exp (quantLogAdditiveJetGrowth H k s) * (1 + 2 * (L : ℝ)) ^ J := by
    dsimp [A]
    rw [norm_mul]
    have hTaylor := quantLogAdditiveJet_norm hH k m s (z := 1) (by simp)
    simp only [mul_one] at hTaylor
    exact mul_le_mul hTaylor (quantLogToricJet_norm_le a pivot hap hpivot ell nu hell horder)
      (norm_nonneg _) (Real.exp_nonneg _)
  have hdiff : ‖1 - Complex.exp (-v)‖ / ‖quantLogFixedDefect alpha a‖ ≤
      ‖q‖ * Real.exp ‖v‖ := by
    have hv' := quantLog_exp_sub_one_norm_le (-v)
    rw [norm_neg, norm_sub_rev] at hv'
    refine (div_le_div_of_nonneg_right hv' (norm_nonneg _)).trans_eq ?_
    rw [show ‖v‖ = ‖q‖ * ‖quantLogFixedDefect alpha a‖ by simp only [v, norm_mul]]
    field_simp [norm_ne_zero_iff.mpr hLambda]
  rw [hfactor, norm_div, norm_mul, norm_mul, mul_div_assoc]
  calc
    _ ≤ (Real.exp (quantLogAdditiveJetGrowth H k s) * (1 + 2 * (L : ℝ)) ^ J *
        Real.exp ((s : ℝ) * L * quantLogFixedLogMass alpha)) *
        ((s : ℝ) * L * Real.exp ((s : ℝ) * L * quantLogFixedLogMass alpha)) := by
      apply mul_le_mul
      · exact mul_le_mul hA ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hu))
          (norm_nonneg _) (by positivity)
      · exact hdiff.trans (mul_le_mul hq (Real.exp_le_exp.mpr hv) (Real.exp_nonneg _) (by positivity))
      · positivity
      · positivity
    _ = _ := by
      rw [show 2 * (s : ℝ) * L * quantLogFixedLogMass alpha =
        (s : ℝ) * L * quantLogFixedLogMass alpha +
          (s : ℝ) * L * quantLogFixedLogMass alpha by ring, Real.exp_add]
      ring

end Erdos269Proof

end

/- Inlined local module QuantLogNormalizedJetSchedule. -/
section




/-! Putting the normalized jet and denominator costs on the interpolation scale. -/

namespace Erdos269Proof

open Finset

noncomputable def quantLogDenLogMass {n : ℕ} (alpha : Fin n → ℚ) : ℝ :=
  ∑ i, Real.log (alpha i).den

theorem quantLogDenLogMass_nonneg {n : ℕ} (alpha : Fin n → ℚ) :
    0 ≤ quantLogDenLogMass alpha := by
  unfold quantLogDenLogMass
  exact sum_nonneg (fun i _ => Real.log_nonneg (by exact_mod_cast (alpha i).den_pos))

theorem quantLogJetDenominator_exp_bound {n : ℕ} (alpha : Fin n → ℚ) (a : Fin n → ℤ)
    (pivot : Fin n) (hap : a pivot ≠ 0) (H J U : ℕ) {B : ℝ}
    (hB : |(a pivot : ℝ)| ≤ B) :
    (quantLogJetDenominator alpha a pivot H J U : ℝ) ≤
      Real.exp ((Real.log 4 + 4) * (H : ℝ) * J + (J : ℝ) * Real.log B +
        (U : ℝ) * quantLogDenLogMass alpha) := by
  have hL : 0 < (Nat.lcmUpto H : ℝ) := by exact_mod_cast Nat.lcmUpto_pos H
  have hP : 0 < ((a pivot).natAbs : ℝ) := by exact_mod_cast (Int.natAbs_pos.mpr hap)
  have hP' : ((a pivot).natAbs : ℝ) ≤ B := by simpa only [Nat.cast_natAbs, Int.cast_abs] using hB
  have hd (i : Fin n) : 0 < ((alpha i).den : ℝ) := by exact_mod_cast (alpha i).den_pos
  have logL := Chebyshev.psi_le_const_mul_self (x := H) (Nat.cast_nonneg H)
  rw [Chebyshev.psi_eq_log_lcmUpto] at logL
  have logP := Real.log_le_log hP hP'
  have hDen : 0 < (quantLogJetDenominator alpha a pivot H J U : ℝ) := by
    exact_mod_cast quantLogJetDenominator_pos alpha a pivot hap H J U
  apply (Real.log_le_iff_le_exp hDen).mp
  unfold quantLogJetDenominator quantLogDenLogMass
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ hL.ne') (pow_ne_zero _ hP.ne'))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hd i).ne')),
    Real.log_mul (pow_ne_zero _ hL.ne') (pow_ne_zero _ hP.ne'),
    Real.log_prod (fun i _ => pow_ne_zero _ (hd i).ne')]
  simp only [Real.log_pow]
  rw [← Finset.mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left logL (Nat.cast_nonneg (α := ℝ) J)
  have h₂ := mul_le_mul_of_nonneg_left logP (Nat.cast_nonneg (α := ℝ) J)
  linarith

theorem quantLogJetDenominator_schedule_bound {n : ℕ} (alpha : Fin n → ℚ) (a : Fin n → ℤ)
    (pivot : Fin n) (hap : a pivot ≠ 0) (H S L T K : ℕ) {B heightCost : ℝ}
    (hB : |(a pivot : ℝ)| ≤ B)
    (hH : (H : ℝ) * T ≤ heightCost * K) (hS : L * S ≤ K)
    (hlog : (T : ℝ) * Real.log B ≤ K) :
    (quantLogJetDenominator alpha a pivot H ((n + 1) * T) (((n + 1) * S) * L) : ℝ) ≤
      Real.exp (((n : ℝ) + 1) * ((Real.log 4 + 4) * heightCost + 1 + quantLogDenLogMass alpha) * K) := by
  refine (quantLogJetDenominator_exp_bound alpha a pivot hap H _ _ hB).trans ?_
  apply Real.exp_le_exp.mpr
  have hc : 0 ≤ Real.log 4 + 4 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hS' : (S : ℝ) * L ≤ K := by exact_mod_cast (mul_comm L S ▸ hS)
  push_cast
  calc
    _ = ((n : ℝ) + 1) *
      ((Real.log 4 + 4) * ((H : ℝ) * T) + T * Real.log B +
        ((S : ℝ) * L) * quantLogDenLogMass alpha) := by ring
    _ ≤ ((n : ℝ) + 1) *
      ((Real.log 4 + 4) * (heightCost * K) + K + K * quantLogDenLogMass alpha) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hH hc) hlog)
            (mul_le_mul_of_nonneg_right hS' (quantLogDenLogMass_nonneg alpha))) (by positivity)
    _ = _ := by ring

noncomputable def quantLogJetExponentialCost {n : ℕ} (alpha : Fin n → ℚ)
    (E : ℕ) (toricCost : ℝ) : ℝ :=
  1 + Real.log (2 + 2 * ((n : ℝ) + 1) * E) +
    (3 * ((n : ℝ) + 1) + 1) + ((n : ℝ) + 1) * (toricCost + 4 * quantLogFixedLogMass alpha)

theorem quantLogJetExponentialCost_nonneg {n : ℕ} (alpha : Fin n → ℚ)
    (E : ℕ) {toricCost : ℝ} (htoric : 0 ≤ toricCost) :
    0 ≤ quantLogJetExponentialCost alpha E toricCost := by
  unfold quantLogJetExponentialCost
  have hm := quantLogFixedLogMass_nonneg alpha
  have h := Real.log_nonneg (show 1 ≤ 2 + 2 * ((n : ℝ) + 1) * (E : ℝ) by
    linarith [show 0 ≤ 2 * ((n : ℝ) + 1) * (E : ℝ) by positivity])
  positivity

theorem quantLogJet_schedule_bounds {n H E S L T K : ℕ}
    (hH : 0 < H) (hL : 1 ≤ L) (hK : 1 ≤ K) (hHE : H * E = S)
    (hLS : L * S ≤ K) {toricCost : ℝ}
    (htoric : (T : ℝ) * Real.log (1 + 2 * (L : ℝ)) ≤ toricCost * K)
    (alpha : Fin n → ℚ) (ha : ∀ i, 0 < alpha i) (a : Fin n → ℤ) (pivot : Fin n)
    (hap : a pivot ≠ 0) (hLambda : quantLogFixedDefect alpha a ≠ 0)
    (hpivot : ∀ i, |(a i : ℝ)| ≤ |(a pivot : ℝ)|)
    (k m s : ℕ) (ell nu : Fin n → ℕ) (hk : k ≤ K) (hs : s ≤ (n + 1) * S)
    (hell : ∀ i, ell i ≤ L) (horder : m + ∑ i ∈ univ.erase pivot, nu i ≤ (n + 1) * T) :
    (∀ z, ‖z‖ ≤ 2 → ‖quantLogJetCorrected alpha a pivot H k m s ell nu z‖ ≤
      Real.exp (quantLogJetExponentialCost alpha E toricCost * K)) ∧
    ‖quantLogJetDefectQuotient alpha a pivot H k m s ell nu‖ ≤
      Real.exp (quantLogJetExponentialCost alpha E toricCost * K) := by
  let W := (n : ℝ) + 1
  let A := 1 + Real.log (2 + 2 * W * (E : ℝ))
  let M := quantLogFixedLogMass alpha
  have hM : 0 ≤ M := quantLogFixedLogMass_nonneg alpha
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hS' : (S : ℝ) * L ≤ K := by exact_mod_cast (mul_comm L S ▸ hLS)
  have hHE' : (H : ℝ) * E = S := by exact_mod_cast hHE
  have hs' : (s : ℝ) ≤ W * S := by dsimp [W]; exact_mod_cast hs
  have hSL : (s : ℝ) * L ≤ W * K := calc
    _ ≤ (W * S) * L := mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg _)
    _ = W * ((S : ℝ) * L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hS' hW
  have hsK : (s : ℝ) ≤ W * K := (le_mul_of_one_le_right (Nat.cast_nonneg _) hL').trans hSL
  have harg : 1 + (2 * (s : ℝ) + 1) / H ≤ 2 + 2 * W * E := by
    have hval := (div_le_iff₀ hH').mpr (show 2 * (s : ℝ) + 1 ≤ (1 + 2 * W * E) * H by
      have h₀ : (s : ℝ) ≤ W * ((H : ℝ) * E) := by simpa only [hHE'] using hs'
      linarith only [h₀, hH1])
    linarith
  have hA : 0 ≤ A := by
    dsimp [A]
    have h := Real.log_nonneg (show 1 ≤ 2 + 2 * W * (E : ℝ) by nlinarith [mul_nonneg hW (Nat.cast_nonneg (α := ℝ) E)])
    linarith
  have hlog := Real.log_le_log (show 0 < 1 + (2 * (s : ℝ) + 1) / H by positivity) harg
  have hadditive : quantLogAdditiveJetGrowth H k s ≤ (A + 2 * W + 1) * K := by
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) (Nat.cast_nonneg (α := ℝ) k)
    have h₂ := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ K by exact_mod_cast hk) hA
    dsimp [quantLogAdditiveJetGrowth, A] at *
    linarith
  have htor : (((n + 1) * T : ℕ) : ℝ) * Real.log (1 + 2 * (L : ℝ)) ≤ W * (toricCost * K) := by
    simpa only [W, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc] using
      mul_le_mul_of_nonneg_left htoric hW
  have hpow : (1 + 2 * (L : ℝ)) ^ ((n + 1) * T) =
      Real.exp ((((n + 1) * T : ℕ) : ℝ) * Real.log (1 + 2 * (L : ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  have htotal : quantLogAdditiveJetGrowth H k s +
      (((n + 1) * T : ℕ) : ℝ) * Real.log (1 + 2 * (L : ℝ)) + (4 * ((s : ℝ) * L) * M) +
      W * K ≤ quantLogJetExponentialCost alpha E toricCost * K := by
    have hnorm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSL
      (by norm_num : (0 : ℝ) ≤ 4)) hM
    dsimp [quantLogJetExponentialCost, A, W, M] at *
    linarith
  constructor
  · intro z hz
    refine (quantLogJetCorrected_norm_le hH alpha a pivot hap hpivot k m s ell nu hell
      (by omega : ∑ i ∈ univ.erase pivot, nu i ≤ (n + 1) * T) hz).trans ?_
    rw [hpow, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h : 0 ≤ W * K := mul_nonneg hW (Nat.cast_nonneg _)
    dsimp [M] at htotal
    linarith
  · refine (quantLogJetDefectQuotient_norm_le hH alpha ha a pivot hap hLambda hpivot k m s ell nu hell
      (by omega : ∑ i ∈ univ.erase pivot, nu i ≤ (n + 1) * T)).trans ?_
    have hsmall : (s : ℝ) * L ≤ Real.exp (W * K) := hSL.trans
      (le_trans (by linarith) (Real.add_one_le_exp _))
    rw [hpow, ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall (Real.exp_nonneg _))
      (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hnorm : 0 ≤ ((s : ℝ) * L) * M := by positivity
    dsimp [M] at htotal hnorm
    linarith

theorem quantLog_fixed_schedule_budgets (n A Q C k : ℕ)
    (hn : 2 ≤ n) (hA : 4 * (n + 2) ≤ A) (hQA : A ≤ Q)
    (hQ : C * A ^ (n + 1) ≤ Q) (hk : 1 ≤ k)
    {B : ℝ} (hlogB : Real.log B ≤ k)
    (hlogL : Real.log (1 + 2 * ((A * Q ^ (n - 1) : ℕ) : ℝ)) ≤ k) :
    let E := A ^ n
    let T := Q ^ n
    let L := A * Q ^ (n - 1)
    let K := E * T * k
    let S := C * A ^ n * E * k
    let H := C * A ^ n * k
    H * E = S ∧ (H : ℝ) * T ≤ (C : ℝ) * K ∧ L * S ≤ K ∧
      (T : ℝ) * Real.log B ≤ K ∧ (T : ℝ) * Real.log (1 + 2 * (L : ℝ)) ≤ K := by
  obtain ⟨hHE, hHT, hLS, -⟩ := fixed_base_interpolation_integer_parameters n A Q C k hn hA hQA hQ hk
  have hE : 1 ≤ A ^ n := Nat.one_le_pow _ _ (by omega)
  have hbase : ((Q ^ n : ℕ) : ℝ) * (k : ℝ) ≤ ((A ^ n * Q ^ n * k : ℕ) : ℝ) := by
    exact_mod_cast (show Q ^ n * k ≤ A ^ n * Q ^ n * k from Nat.mul_le_mul_right k
      (by simpa only [one_mul] using Nat.mul_le_mul_right (Q ^ n) hE))
  refine ⟨hHE, ?_, hLS, ?_, ?_⟩
  · exact le_of_eq (by exact_mod_cast hHT)
  · exact (mul_le_mul_of_nonneg_left hlogB (Nat.cast_nonneg _)).trans hbase
  · exact (mul_le_mul_of_nonneg_left hlogL (Nat.cast_nonneg _)).trans hbase

end Erdos269Proof

end

/- Inlined local module QuantLogMixedDeterminant. -/
section


/-! Analytic vanishing in the determinant terms with a few perturbed rows. -/

namespace Erdos269Proof

open Finset Matrix Module

/-- Replacing `s.card` rows with arbitrary entire rows preserves a Taylor
factor from the other rows. -/
theorem interpolation_det_factor_with_replaced_rows {N M : ℕ}
    (s : Finset (Fin N)) (low high replacement : Fin N → Fin N → ℂ → ℂ)
    (hlow : ∀ i j, Differentiable ℂ (low i j))
    (hhigh : ∀ i j, Differentiable ℂ (high i j))
    (hreplacement : ∀ i j, Differentiable ℂ (replacement i j))
    (V : Submodule ℂ (Fin N → ℂ)) (hV : ∀ i z, (fun j => low i j z) ∈ V) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ z,
      (Matrix.of fun i j => if i ∈ s then replacement i j z else low i j z + z ^ M * high i j z).det =
        z ^ (M * (N - s.card - finrank ℂ V)) * f z := by
  classical
  let K := M * (N - s.card - finrank ℂ V)
  let row (tag : Fin N → Bool) (z : ℂ) (i j : Fin N) : ℂ :=
    if i ∈ s then (if tag i then replacement i j z else 0)
    else if tag i then high i j z else low i j z
  let C (tag : Fin N → Bool) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ := Matrix.of (row tag z)
  let term (tag : Fin N → Bool) (i : Fin N) := if tag i = true ∧ i ∉ s then M else 0
  let weight (tag : Fin N → Bool) := ∑ i, term tag i
  have hzero (tag : Fin N → Bool) (z : ℂ) (hw : weight tag < K) : (C tag z).det = 0 := by
    by_contra hc
    let hi := univ.filter fun i : Fin N => tag i = true
    let lo := univ.filter fun i : Fin N => ¬ tag i = true
    let good := hi.filter fun i => i ∉ s
    have hloe (i : Fin N) (h : i ∈ lo) : C tag z i ∈ V := by
      have htag : ¬ tag i = true := (mem_filter.mp h).2
      change row tag z i ∈ V
      by_cases hs : i ∈ s
      · change (fun j => row tag z i j) ∈ V
        have hrow : (fun j => row tag z i j) = 0 := by funext j; simp [row, hs, htag]
        rw [hrow]
        exact V.zero_mem
      · simpa only [row, ite_eq_right hs, ite_eq_right htag] using hV i z
    have hlowCard := interpolation_det_card_rows_mem (C tag z) hc V lo hloe
    have hsum : hi.card + lo.card = N := by
      simpa only [hi, lo, card_univ, Fintype.card_fin] using
        (card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (fun i => tag i = true))
    have hpart : (hi.filter fun i => i ∈ s).card + good.card = hi.card :=
      card_filter_add_card_filter_not (s := hi) (fun i => i ∈ s)
    have hbad : (hi.filter fun i => i ∈ s).card ≤ s.card :=
      card_le_card (fun _ h => (mem_filter.mp h).2)
    have hmin : N - s.card - finrank ℂ V ≤ good.card := by omega
    have hweight : weight tag = M * good.card := by
      dsimp only [weight, term]
      rw [← sum_filter]
      simp [good, hi, Finset.filter_filter, Nat.mul_comm]
    rw [hweight] at hw
    exact (not_le_of_gt hw) (Nat.mul_le_mul_left M hmin)
  let f (z : ℂ) : ℂ := ∑ tag : Fin N → Bool,
    if K ≤ weight tag then z ^ (weight tag - K) * (C tag z).det else 0
  refine ⟨f, ?_, fun z => ?_⟩
  · apply Differentiable.fun_sum
    intro tag _
    split_ifs
    · apply (differentiable_pow _).mul
      have hrow (i j : Fin N) : Differentiable ℂ (row tag · i j) := by
        by_cases hs : i ∈ s
        · by_cases htag : tag i = true
          · simpa [row, hs, htag] using hreplacement i j
          · simp [row, hs, htag]
        · by_cases htag : tag i = true
          · simpa [row, hs, htag] using hhigh i j
          · simpa [row, hs, htag] using hlow i j
      change Differentiable ℂ (fun z => (Matrix.of (row tag z)).det)
      simp only [Matrix.det_apply', Matrix.of_apply]
      fun_prop
    · exact differentiable_const _
  · let pre (i : Fin N) (b : Bool) (j : Fin N) : ℂ :=
      if i ∈ s then (if b then replacement i j z else 0)
      else if b then z ^ M * high i j z else low i j z
    have hexp : (Matrix.of fun i j => if i ∈ s then replacement i j z
        else low i j z + z ^ M * high i j z).det =
        ∑ tag : Fin N → Bool, z ^ weight tag * (C tag z).det := by
      have hrow : (fun i j => if i ∈ s then replacement i j z else low i j z + z ^ M * high i j z) =
          fun i => ∑ b : Bool, pre i b := by
        funext i j
        by_cases hs : i ∈ s <;> simp [pre, hs, add_comm]
      change detRowAlternating (fun i j => if i ∈ s then replacement i j z
        else low i j z + z ^ M * high i j z) = _
      rw [hrow]
      have h := (detRowAlternating (R := ℂ) (n := Fin N)).toMultilinearMap.map_sum_finset
        (g := pre) (A := fun _ => univ)
      simp only [AlternatingMap.coe_multilinearMap, Fintype.piFinset_univ] at h
      rw [h]
      apply sum_congr rfl
      intro tag _
      have hpoint : (fun i => pre i (tag i)) = fun i => z ^ term tag i • row tag z i := by
        funext i j
        by_cases hs : i ∈ s <;> by_cases htag : tag i = true <;> simp [pre, term, row, hs, htag]
      rw [hpoint, (detRowAlternating (R := ℂ) (n := Fin N)).map_smul_univ, smul_eq_mul,
        prod_pow_eq_pow_sum]
      rfl
    rw [hexp]
    change _ = z ^ K * f z
    dsimp only [f]
    rw [mul_sum]
    apply sum_congr rfl
    intro tag _
    split_ifs with hw
    · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hw]
    · rw [hzero tag z (lt_of_not_ge hw), mul_zero, mul_zero]

end Erdos269Proof

end

/- Inlined local module QuantLogDeterminantRowExpansion. -/
section


/-! Grouping perturbation terms by the number of replaced determinant rows. -/

namespace Erdos269Proof

open Finset Matrix

noncomputable def replaceInterpolationRows {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    (s : Finset (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if i ∈ s then B i j else A i j

theorem interpolation_det_row_perturbation_bound {N q : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    (δ : ℂ) (hδ : ‖δ‖ ≤ 1) {small large : ℝ} (hsmall : 0 ≤ small) (hlarge : 0 ≤ large)
    (hgood : ∀ s : Finset (Fin N), s.card < q → ‖(replaceInterpolationRows A B s).det‖ ≤ small)
    (hany : ∀ s : Finset (Fin N), ‖(replaceInterpolationRows A B s).det‖ ≤ large) :
    ‖(A + δ • B).det‖ ≤ (2 : ℝ) ^ N * (small + ‖δ‖ ^ q * large) := by
  classical
  let S (tag : Fin N → Bool) := univ.filter fun i => tag i = true
  let row (tag : Fin N → Bool) (i j : Fin N) : ℂ := if tag i then B i j else A i j
  have hrow (tag : Fin N → Bool) : Matrix.of (row tag) = replaceInterpolationRows A B (S tag) := by
    ext i j
    simp [replaceInterpolationRows, S, row]
  have hexp : (A + δ • B).det = ∑ tag : Fin N → Bool, δ ^ (S tag).card * (Matrix.of (row tag)).det := by
    let pre (i : Fin N) (b : Bool) (j : Fin N) : ℂ := if b then δ * B i j else A i j
    have hA : (fun i j => (A + δ • B) i j) = fun i => ∑ b : Bool, pre i b := by
      funext i j
      simp [pre, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_comm]
    change detRowAlternating (fun i j => (A + δ • B) i j) = _
    rw [hA]
    have hx := (detRowAlternating (R := ℂ) (n := Fin N)).toMultilinearMap.map_sum_finset
      (g := pre) (A := fun _ => univ)
    simp only [AlternatingMap.coe_multilinearMap, Fintype.piFinset_univ] at hx
    rw [hx]
    apply sum_congr rfl
    intro tag _
    have hterm : (fun i => pre i (tag i)) = (fun i => (if tag i then δ else 1) • row tag i) := by
      funext i j
      by_cases h : tag i = true <;> simp [pre, row, h]
    have hprod : (∏ i, if tag i then δ else (1 : ℂ)) = δ ^ (S tag).card := by
      rw [← prod_filter, prod_const]
    rw [hterm, (detRowAlternating (R := ℂ) (n := Fin N)).map_smul_univ, smul_eq_mul, hprod] <;> rfl
  rw [hexp]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _tag : Fin N → Bool, (small + ‖δ‖ ^ q * large) := by
      apply sum_le_sum
      intro tag _
      rw [norm_mul, norm_pow, hrow]
      by_cases hs : (S tag).card < q
      · calc
          ‖δ‖ ^ (S tag).card * ‖(replaceInterpolationRows A B (S tag)).det‖ ≤ 1 * small :=
            mul_le_mul (pow_le_one₀ (norm_nonneg _) hδ) (hgood _ hs) (norm_nonneg _) zero_le_one
          _ ≤ _ := by rw [one_mul]; exact le_add_of_nonneg_right (by positivity)
      · calc
          ‖δ‖ ^ (S tag).card * ‖(replaceInterpolationRows A B (S tag)).det‖ ≤ ‖δ‖ ^ q * large :=
            mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hδ (le_of_not_gt hs)) (hany _)
              (norm_nonneg _) (by positivity)
          _ ≤ _ := le_add_of_nonneg_left hsmall
    _ = _ := by simp [nsmul_eq_mul, mul_add]

end Erdos269Proof

end

/- Inlined local module QuantLogAnalyticDeterminantBound. -/
section



/-! A determinant bound separating few-row and many-row perturbations. -/

namespace Erdos269Proof

open Finset Matrix Module

private theorem norm_det_le_of_entry_bound {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) {C : ℝ}
    (h : ∀ i j, ‖A i j‖ ≤ C) : ‖A.det‖ ≤ (N.factorial : ℝ) * C ^ N := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin N), C ^ N := by
      refine sum_le_sum fun σ _ => ?_
      rw [norm_mul, norm_prod]
      have hs : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      rw [hs, one_mul]
      calc
        ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : Fin N, C :=
          prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => h _ _)
        _ = _ := by simp
    _ = _ := by rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private theorem entire_factor_bound_at_one (g f : ℂ → ℂ) (hf : Differentiable ℂ f) (m : ℕ)
    (hfactor : ∀ z, g z = z ^ m * f z) {R C : ℝ} (hR : 1 ≤ R)
    (hbound : ∀ z, ‖z‖ = R → ‖g z‖ ≤ C) : ‖g 1‖ ≤ C / R ^ m := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hs (z : ℂ) (hz : ‖z‖ = R) : ‖f z‖ ≤ C / R ^ m := by
    apply (le_div_iff₀ (pow_pos hRpos m)).mpr
    have h := hbound z hz
    rw [hfactor z, norm_mul, norm_pow, hz] at h
    simpa only [mul_comm] using h
  have hi : ‖f 1‖ ≤ C / R ^ m := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball 0 R)
      Metric.isBounded_ball hf.diffContOnCl (fun z hz => hs z ?_) ?_
    · rw [frontier_ball 0 hRpos.ne'] at hz
      simpa using hz
    · rw [closure_ball 0 hRpos.ne']
      simpa using hR
  simpa only [hfactor 1, one_pow, one_mul] using hi

/-- A small number of perturbed rows preserves analytic vanishing. A large
number contributes a correspondingly high power of `δ`. -/
theorem interpolation_analytic_perturbation_bound {N M q : ℕ}
    (low high : Fin N → Fin N → ℂ → ℂ)
    (hlow : ∀ i j, Differentiable ℂ (low i j)) (hhigh : ∀ i j, Differentiable ℂ (high i j))
    (V : Submodule ℂ (Fin N → ℂ)) (hV : ∀ i z, (fun j => low i j z) ∈ V)
    (B : Matrix (Fin N) (Fin N) ℂ) (δ : ℂ) (hδ : ‖δ‖ ≤ 1) {R C : ℝ}
    (hR : 1 ≤ R) (hC : 0 ≤ C) (hB : ∀ i j, ‖B i j‖ ≤ C)
    (hG : ∀ i j z, ‖z‖ ≤ R → ‖low i j z + z ^ M * high i j z‖ ≤ C) :
    ‖((Matrix.of fun i j => low i j 1 + (1 : ℂ) ^ M * high i j 1) + δ • B).det‖ ≤
      (2 : ℝ) ^ N * ((N.factorial : ℝ) * C ^ N / R ^ (M * (N - q - finrank ℂ V)) +
        ‖δ‖ ^ q * ((N.factorial : ℝ) * C ^ N)) := by
  let G (z : ℂ) : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => low i j z + z ^ M * high i j z
  let P : ℝ := (N.factorial : ℝ) * C ^ N
  let m := M * (N - q - finrank ℂ V)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hmix (s : Finset (Fin N)) (z : ℂ) (hz : ‖z‖ ≤ R) :
      ‖(replaceInterpolationRows (G z) B s).det‖ ≤ P := by
    apply norm_det_le_of_entry_bound
    intro i j
    by_cases hs : i ∈ s
    · simpa only [replaceInterpolationRows, Matrix.of_apply, ite_eq_left hs] using hB i j
    · simpa only [replaceInterpolationRows, Matrix.of_apply, ite_eq_right hs, G] using hG i j z hz
  apply interpolation_det_row_perturbation_bound (q := q) (G 1) B δ hδ
    (div_nonneg hP (pow_nonneg hRpos.le m)) hP ?_ ?_
  · intro s hs
    obtain ⟨f, hf, hfactor⟩ := interpolation_det_factor_with_replaced_rows s low high
      (fun i j _ => B i j) hlow hhigh (fun _ _ => differentiable_const _) V hV
    have h := entire_factor_bound_at_one (fun z => (replaceInterpolationRows (G z) B s).det)
      f hf (M * (N - s.card - finrank ℂ V)) hfactor hR
      (fun z hz => hmix s z hz.le)
    refine h.trans (div_le_div_of_nonneg_left hP (pow_pos hRpos m) ?_)
    apply pow_le_pow_right₀ hR
    exact Nat.mul_le_mul_left M (by omega)
  · intro s
    exact hmix s 1 (by simpa using hR)

end Erdos269Proof

end

/- Inlined local module QuantLogScalarDeterminant. -/
section


/-! Arithmetic and analytic scalar comparisons for the interpolation determinant. -/

namespace Erdos269Proof

open Matrix

theorem interpolation_integer_det_lower_bound {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    {D : ℕ} (hD : 0 < D) (hd : A.det ≠ 0)
    (hclear : ∀ i j, ∃ z : ℤ, (z : ℂ) = (D : ℂ) * A i j) :
    ((D : ℝ) ^ N)⁻¹ ≤ ‖A.det‖ := by
  choose z hz using hclear
  let Z := Matrix.of z
  have hZ : Z.map (Int.castRingHom ℂ) = (D : ℂ) • A := by ext i j; exact hz i j
  have hdet : (Z.det : ℂ) = (D : ℂ) ^ N * A.det := by
    have hm := (Int.castRingHom ℂ).map_det Z
    change (Z.det : ℂ) = (Z.map (Int.castRingHom ℂ)).det at hm
    rw [hZ, Matrix.det_smul, Fintype.card_fin] at hm
    exact hm
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hZne : Z.det ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hdet
    exact (mul_ne_zero (pow_ne_zero _ hD') hd) hdet.symm
  have hnorm : 1 ≤ ‖(Z.det : ℂ)‖ := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |Z.det| by have := abs_pos.mpr hZne; omega)
  rw [hdet, norm_mul, norm_pow, Complex.norm_natCast] at hnorm
  rw [← one_div]
  apply (div_le_iff₀ (pow_pos (by exact_mod_cast hD) N)).mpr
  simpa only [mul_comm] using hnorm

theorem interpolation_determinant_scalar_margin {N m q : ℕ} (hN : 1 ≤ N)
    {K C D δ : ℝ} (hK : 1 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hlog : Real.log N ≤ K) (hm : (C + D + 4) * N * K ≤ (m : ℝ) * Real.log 2)
    (hq : δ ^ q ≤ Real.exp (-((C + D + 4) * N * K))) :
    let F := (N.factorial : ℝ) * (Real.exp (C * K)) ^ N
    (2 : ℝ) ^ N * (F / (2 : ℝ) ^ m + δ ^ q * F) < Real.exp (-(D * N * K)) := by
  let F := (N.factorial : ℝ) * (Real.exp (C * K)) ^ N
  let X := (C + D + 4) * N * K
  change (2 : ℝ) ^ N * (F / (2 : ℝ) ^ m + δ ^ q * F) < Real.exp (-(D * N * K))
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hN'
  have htail : ((2 : ℝ) ^ m)⁻¹ ≤ Real.exp (-X) := by
    rw [show (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)], ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg hm)
  have hfact : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * K) := by
    calc
      (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ = Real.exp ((N : ℝ) * Real.log N) := by rw [Real.exp_nat_mul, Real.exp_log hNpos]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog hNpos.le)
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : (2 : ℝ) ^ N ≤ Real.exp ((N : ℝ) * K) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hlog2.trans hK) hNpos.le)
  have hpre : (2 : ℝ) ^ N * F ≤ Real.exp ((C + 2) * N * K) := by
    dsimp [F]
    calc
      _ ≤ Real.exp ((N : ℝ) * K) * (Real.exp ((N : ℝ) * K) * Real.exp (C * K) ^ N) := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hbig : (1 : ℝ) ≤ (N : ℝ) * K := one_le_mul_of_one_le_of_one_le hN' hK
  have hlast : 2 * Real.exp (-(2 * N * K)) < 1 := by
    nth_rw 1 [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.exp_add]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  calc
    (2 : ℝ) ^ N * (F / (2 : ℝ) ^ m + δ ^ q * F) = (2 : ℝ) ^ N * F * (((2 : ℝ) ^ m)⁻¹ + δ ^ q) := by
      rw [div_eq_mul_inv]; ring
    _ ≤ Real.exp ((C + 2) * N * K) * (2 * Real.exp (-X)) := by
      apply mul_le_mul hpre _ (by positivity) (Real.exp_nonneg _)
      linarith [add_le_add htail hq]
    _ = Real.exp (-(D * N * K)) * (2 * Real.exp (-(2 * N * K))) := by
      calc
        _ = 2 * (Real.exp ((C + 2) * N * K) * Real.exp (-X)) := by ring
        _ = 2 * (Real.exp (-(D * N * K)) * Real.exp (-(2 * N * K))) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          congr 1
          dsimp [X]
          ring
        _ = _ := by ring
    _ < _ := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hlast (Real.exp_pos (-(D * N * K)))

end Erdos269Proof

end

/- Inlined local module QuantLogFixedBaseCore. -/
section



/-! The interpolation certificate gives a defect bound with linear height loss. -/

namespace Erdos269Proof

open Matrix Module

theorem fixed_base_matrix_defect_lower_bound {N M : ℕ} (hN : 8 ≤ N)
    (low high : Fin N → Fin N → ℂ → ℂ)
    (hlow : ∀ i j, Differentiable ℂ (low i j)) (hhigh : ∀ i j, Differentiable ℂ (high i j))
    (V : Submodule ℂ (Fin N → ℂ)) (hV : ∀ i z, (fun j => low i j z) ∈ V)
    (hdim : 2 * finrank ℂ V ≤ N)
    (A B : Matrix (Fin N) (Fin N) ℂ) (δ : ℂ) (hdet : A.det ≠ 0)
    (hA : A = (Matrix.of fun i j => low i j 1 + (1 : ℂ) ^ M * high i j 1) + δ • B)
    {K C D : ℝ} (hK : 1 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D) (hlog : Real.log N ≤ K)
    (hM : 4 * (C + D + 4) * K ≤ (M : ℝ) * Real.log 2)
    (hB : ∀ i j, ‖B i j‖ ≤ Real.exp (C * K))
    (hG : ∀ i j z, ‖z‖ ≤ 2 → ‖low i j z + z ^ M * high i j z‖ ≤ Real.exp (C * K))
    {Den : ℕ} (hDen : 0 < Den) (hDsize : (Den : ℝ) ≤ Real.exp (D * K))
    (hclear : ∀ i j, ∃ a : ℤ, (a : ℂ) = (Den : ℂ) * A i j) :
    Real.exp (-(8 * (C + D + 4) * K)) < ‖δ‖ := by
  by_contra! hδ
  let q := N / 4
  let r := N - q - finrank ℂ V
  let m := M * r
  let L := (C + D + 4) * K
  let X := L * N
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hδ1 : ‖δ‖ ≤ 1 := hδ.trans (Real.exp_le_one_iff.mpr (by dsimp [L] at hL; linarith))
  have hnq : N ≤ 8 * q := by dsimp [q]; omega
  have hnr : N ≤ 4 * r := by dsimp [r, q]; omega
  have h1 : X ≤ (m : ℝ) * Real.log 2 := by
    calc
      X ≤ L * (4 * r) := mul_le_mul_of_nonneg_left (by exact_mod_cast hnr) hL
      _ = 4 * (C + D + 4) * K * r := by dsimp [L]; ring
      _ ≤ (M : ℝ) * Real.log 2 * r := mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _)
      _ = _ := by dsimp [m]; push_cast; ring
  have h2 : ‖δ‖ ^ q ≤ Real.exp (-X) := by
    have hbig : X ≤ (q : ℝ) * (8 * (C + D + 4) * K) := by
      calc
        X ≤ L * (8 * q) := mul_le_mul_of_nonneg_left (by exact_mod_cast hnq) hL
        _ = _ := by dsimp [L]; ring
    calc
      ‖δ‖ ^ q ≤ Real.exp (-(8 * (C + D + 4) * K)) ^ q := pow_le_pow_left₀ (norm_nonneg _) hδ _
      _ ≤ Real.exp (-X) := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by linarith)
  have h3 : ((C + D + 4) * (N : ℝ) * K) = X := by dsimp [X, L]; ring
  have hupper := interpolation_analytic_perturbation_bound (q := q) low high hlow hhigh
    V hV B δ hδ1 (by norm_num : (1 : ℝ) ≤ 2) (Real.exp_nonneg _) hB hG
  rw [← hA] at hupper
  have hstrict := interpolation_determinant_scalar_margin (N := N) (m := m) (q := q)
    (by omega) hK hC hD (norm_nonneg δ) hlog (h3.trans_le h1) (by rwa [h3])
  have hlowDet : Real.exp (-(D * N * K)) ≤ ‖A.det‖ := by
    have hDenpos : 0 < (Den : ℝ) := by exact_mod_cast hDen
    calc
      _ = (Real.exp (D * K) ^ N)⁻¹ := by rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
      _ ≤ ((Den : ℝ) ^ N)⁻¹ := inv_anti₀ (pow_pos hDenpos _) (pow_le_pow_left₀ hDenpos.le hDsize _)
      _ ≤ _ := interpolation_integer_det_lower_bound A hDen hdet hclear
  exact (not_lt_of_ge hlowDet) (hupper.trans_lt hstrict)

end Erdos269Proof

end

/- Inlined local module QuantLogNormalizedJetCore. -/
section




/-! The fixed-base determinant estimate for the actual normalized word jets. -/

namespace Erdos269Proof

open Matrix Module

noncomputable def quantLogJetDenominatorCost {n : ℕ} (alpha : Fin n → ℚ)
    (heightCost : ℝ) : ℝ :=
  ((n : ℝ) + 1) * ((Real.log 4 + 4) * heightCost + 1 + quantLogDenLogMass alpha)

theorem quantLogJetDenominatorCost_nonneg {n : ℕ} (alpha : Fin n → ℚ)
    {heightCost : ℝ} (h : 0 ≤ heightCost) :
    0 ≤ quantLogJetDenominatorCost alpha heightCost := by
  unfold quantLogJetDenominatorCost
  have h₁ := quantLogDenLogMass_nonneg alpha
  have h₂ := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  positivity

noncomputable def quantLogJetArithmeticMatrix {n N : ℕ} (alpha : Fin n → ℚ)
    (a : Fin n → ℤ) (pivot : Fin n) (H : ℕ)
    (m s k : Fin N → ℕ) (nu ell : Fin N → Fin n → ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => (quantLogJetArithmetic alpha a pivot H (k j) (m i) (s i) (ell j) (nu i) : ℂ)

theorem quantLogJet_normalized_core {n N H E S L T K M : ℕ}
    (alpha : Fin (n + 1) → ℚ) (ha : ∀ i, 0 < alpha i)
    (a : Fin (n + 1) → ℤ) (pivot : Fin (n + 1)) (hap : a pivot ≠ 0)
    (hLambda : quantLogFixedDefect alpha a ≠ 0)
    (hpivot : ∀ i, |(a i : ℝ)| ≤ |(a pivot : ℝ)|)
    (m s k : Fin N → ℕ) (nu ell : Fin N → Fin (n + 1) → ℕ)
    (hDet : (quantLogJetArithmeticMatrix alpha a pivot H m s k nu ell).det ≠ 0)
    (hH : 0 < H) (hL : 1 ≤ L) (hK : 1 ≤ K) (hHE : H * E = S) (hLS : L * S ≤ K)
    {B heightCost : ℝ} (hHeightCost : 0 ≤ heightCost) (hB : |(a pivot : ℝ)| ≤ B)
    (hHT : (H : ℝ) * T ≤ heightCost * K) (hTB : (T : ℝ) * Real.log B ≤ K)
    (hTL : (T : ℝ) * Real.log (1 + 2 * (L : ℝ)) ≤ K)
    (hk : ∀ j, k j ≤ K) (hs : ∀ i, s i ≤ (n + 2) * S)
    (hell : ∀ j t, ell j t ≤ L)
    (horder : ∀ i, m i + ∑ j ∈ Finset.univ.erase pivot, nu i j ≤ (n + 2) * T)
    (hN : 8 ≤ N) (hlog : Real.log N ≤ K)
    (hdim : 2 * ((((n + 2) * T) + M) * (((n + 2) * T) + 1) ^ n) ≤ N)
    (hM : 4 * (quantLogJetExponentialCost alpha E 1 +
      quantLogJetDenominatorCost alpha heightCost + 4) * K ≤ (M : ℝ) * Real.log 2) :
    Real.exp (-(8 * (quantLogJetExponentialCost alpha E 1 +
      quantLogJetDenominatorCost alpha heightCost + 4) * K)) <
        ‖quantLogFixedDefect alpha a‖ := by
  obtain ⟨V, low, high, hVrank, hlo, hhi, hV, hsplit⟩ :=
    quantLogJet_corrected_low_high_split alpha a pivot hap H ((n + 2) * T) M k ell m s nu horder
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j =>
    quantLogJetDefectQuotient alpha a pivot H (k j) (m i) (s i) (ell j) (nu i)
  have hBounds (i j : Fin N) :=
    quantLogJet_schedule_bounds hH hL hK hHE hLS (toricCost := 1)
      (by simpa only [one_mul] using hTL) alpha ha a pivot hap hLambda hpivot
      (k j) (m i) (s i) (ell j) (nu i) (hk j) (hs i) (hell j) (horder i)
  have hA : quantLogJetArithmeticMatrix alpha a pivot H m s k nu ell =
      (Matrix.of fun i j => low i j 1 + (1 : ℂ) ^ M * high i j 1) +
        quantLogFixedDefect alpha a • D := by
    ext i j
    simp only [quantLogJetArithmeticMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, D,
      smul_eq_mul]
    rw [← hsplit i j 1]
    exact quantLogJet_defect_exact alpha a pivot H (k j) (m i) (s i) (ell j) (nu i) hLambda
  have hVdim : 2 * finrank ℂ V ≤ N := (Nat.mul_le_mul_left 2 hVrank).trans hdim
  have hG (i j : Fin N) (z : ℂ) (hz : ‖z‖ ≤ 2) :
      ‖low i j z + z ^ M * high i j z‖ ≤ Real.exp (quantLogJetExponentialCost alpha E 1 * K) := by
    rw [← hsplit]
    exact (hBounds i j).1 z hz
  let Den := quantLogJetDenominator alpha a pivot H ((n + 2) * T) (((n + 2) * S) * L)
  have hDen : 0 < Den := quantLogJetDenominator_pos alpha a pivot hap _ _ _
  have hDenSize : (Den : ℝ) ≤ Real.exp (quantLogJetDenominatorCost alpha heightCost * K) :=
    quantLogJetDenominator_schedule_bound alpha a pivot hap H S L T K hB hHT hLS hTB
  have hclear (i j : Fin N) :
      ∃ c : ℤ, (c : ℂ) = (Den : ℂ) * quantLogJetArithmeticMatrix alpha a pivot H m s k nu ell i j :=
    quantLogJetDenominator_common hH alpha a pivot hap (k j) (m i) (s i) (ell j) (nu i)
      (hs i) (horder i) (hell j)
  exact fixed_base_matrix_defect_lower_bound hN low high hlo hhi V hV hVdim
    (quantLogJetArithmeticMatrix alpha a pivot H m s k nu ell) D (quantLogFixedDefect alpha a)
    hDet hA (by exact_mod_cast hK) (quantLogJetExponentialCost_nonneg alpha E (by norm_num))
    (quantLogJetDenominatorCost_nonneg alpha hHeightCost) hlog hM
    (fun i j => (hBounds i j).2) hG hDen hDenSize hclear

end Erdos269Proof

end

/- Inlined local module QuantLogArithmeticMinor. -/
section






/-! The actual normalized arithmetic jet matrix has a nonzero maximal minor. -/

namespace Erdos269Proof

open Finset Matrix

theorem quantLog_exists_nonzero_arithmetic_minor {n K₀ k L S T H : ℕ}
    (hk : 0 < k) (hK : 0 < K₀ * k) (hS : k ≤ S) (hD : 0 < n * L) (hT : 0 < T)
    (hlarge : n ^ n * quantLogMultiplicityConstant n * (n * L) ^ n < S + 1)
    (hTn : n ^ n * quantLogMultiplicityConstant n * (K₀ * k) * (n * L) ^ n < T ^ n * S)
    (hTr : ∀ r ≤ n, n ^ n * quantLogMultiplicityConstant n * (K₀ * k) * (n * L) ^ r < T ^ (r + 1) * S)
    (α : Fin n → ℚ) (hα : QuantLogRationalIndependent α)
    (a : Fin n → ℤ) (pivot : Fin n) (hap : a pivot ≠ 0)
    (havoid : ∀ U ∈ quantLogExceptionalCharacters n ((2 * n) ^ n * (quantLogMultiplicityConstant n * K₀ * (n * L) ^ n)),
      (fun i => (a i : ℚ)) ∉ U) :
    let N := (K₀ * k + 1) * (L + 1) ^ n
    ∃ (m s idx : Fin N → ℕ) (nu ell : Fin N → Fin n → ℕ),
      (quantLogJetArithmeticMatrix α a pivot H m s idx nu ell).det ≠ 0 ∧
      (∀ j, idx j ≤ K₀ * k) ∧ (∀ i, s i ≤ (1 + n) * S) ∧
      (∀ j i, ell j i ≤ L) ∧ (∀ i, m i + ∑ j ∈ univ.erase pivot, nu i j ≤ (1 + n) * T) := by
  classical
  let K := K₀ * k
  let N := (K + 1) * (L + 1) ^ n
  let Col := Fin (K + 1) × (Fin n → Fin (L + 1))
  let Row := QuantLogWordRow (QuantLogColumnLetter pivot) ((1 + n) * S) ((1 + n) * T)
  let β := quantLogRationalUnits α hα.1
  let directions := quantLogColumnDirection a pivot
  let fam := quantLogColumnFamily n K L H
  let scale (r : Row) : ℂ := ((quantLogColumnAddCount r.word).factorial : ℂ)⁻¹
  have ha' : (fun i => (a i : ℚ)) ≠ 0 := by
    intro ha0
    exact hap (Int.cast_eq_zero.mp (congrFun ha0 pivot))
  have hscale (r : Row) : scale r ≠ 0 := inv_ne_zero (by exact_mod_cast (Nat.factorial_pos _).ne')
  obtain ⟨sel, hdet⟩ := quantLog_fixed_base_nonzero_word_minor
    hk hK hS hD hT hlarge hTn hTr β (quantLogRationalUnits_independent α hα)
    (fun i => (a i : ℚ)) ha' havoid directions (quantLogColumnDirection_span a pivot hap).symm
    fam (quantLogColumnFamily_linearIndependent n K L H) (quantLogColumnFamily_bidegLE n K L H)
    scale hscale
  have hcard : Fintype.card Col = N := by simp [Col, N]
  let e : Fin N ≃ Col := (Fintype.equivFinOfCardEq hcard).symm
  let row (i : Fin N) : Row := sel (e i)
  let m (i : Fin N) := quantLogColumnAddCount (row i).word
  let s (i : Fin N) := (row i).1.val
  let ν (i : Fin N) := quantLogColumnToricCount pivot (row i).word
  let idx (j : Fin N) := (e j).1.val
  let ℓ (j : Fin N) (i : Fin n) := ((e j).2 i).val
  refine ⟨m, s, idx, ν, ℓ, ?_, fun j => Nat.le_of_lt_succ (e j).1.isLt, ?_, ?_, ?_⟩
  · let A := quantLogWordMatrix (quantLogOrbitPoint β) directions fam scale
    let B := (A.submatrix sel id).submatrix e e
    have hB : B.det ≠ 0 := by
      dsimp only [B]
      rwa [Matrix.det_submatrix_equiv_self]
    have hAB : quantLogJetArithmeticMatrix α a pivot H m s idx ν ℓ = B := by
      ext i j
      change (quantLogJetArithmetic α a pivot H (idx j) (m i) (s i) (ℓ j) (ν i) : ℂ) =
        scale (row i) * quantLogWordEvaluation (quantLogOrbitPoint β) directions (row i) (fam (e j))
      rw [quantLogWordEvaluation_apply]
      have hjet := quantLogColumnFamily_invDers_orbit (H := H) α (fun i => (hα.1 i).ne')
        a pivot (e j) (s i) (row i).word
      rw [show StrongSix.Thm1.GPt.coords (quantLogOrbitPoint β (row i).1) =
        StrongSix.Thm1.GPt.coords (quantLogOrbitPoint
          (fun i => Units.mk0 (α i : ℂ) (by exact_mod_cast (hα.1 i).ne')) (s i)) from rfl, hjet]
      change _ = ((m i).factorial : ℂ)⁻¹ * (((m i).factorial : ℂ) * _)
      rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos (m i)).ne'), one_mul]
    rwa [hAB]
  · intro i
    exact Nat.le_of_lt_succ (row i).1.isLt
  · intro j i
    exact Nat.le_of_lt_succ ((e j).2 i).isLt
  · intro i
    have h0 : ν i pivot = 0 := by simp [ν, quantLogColumnToricCount]
    have hsum := sum_erase_add (s := univ) (f := ν i) (mem_univ pivot)
    rw [h0, add_zero] at hsum
    rw [hsum]
    exact (quantLogColumnWord_count_length pivot (row i).word).le.trans (row i).word_length_le



end Erdos269Proof

end

/- Inlined local module QuantLogNormalizedJetIntegerCore. -/
section


/-! Instantiating the normalized determinant bound at the integral interpolation schedule. -/

namespace Erdos269Proof

theorem quantLogJet_integer_schedule_core {n : ℕ}
    (alpha : Fin (n + 1) → ℚ) (ha : ∀ i, 0 < alpha i)
    (a : Fin (n + 1) → ℤ) (pivot : Fin (n + 1)) (hap : a pivot ≠ 0)
    (hLambda : quantLogFixedDefect alpha a ≠ 0)
    (hpivot : ∀ i, |(a i : ℝ)| ≤ |(a pivot : ℝ)|)
    (A Q C u : ℕ) (hn : 2 ≤ n + 1) (hA : 4 * ((n + 1) + 2) ≤ A) (hQA : A ≤ Q)
    (hQ : C * A ^ ((n + 1) + 1) ≤ Q) (hC : 1 ≤ C) (hu : 1 ≤ u)
    {B : ℝ} (hB : |(a pivot : ℝ)| ≤ B) (hlogB : Real.log B ≤ u)
    (hlogL : Real.log (1 + 2 * ((A * Q ^ n : ℕ) : ℝ)) ≤ u)
    (hA_saving : 4 * (quantLogJetExponentialCost alpha (A ^ (n + 1)) 1 +
      quantLogJetDenominatorCost alpha C + 4) ≤ (A : ℝ) * Real.log 2) :
    let d := n + 1
    let E := A ^ d
    let T := Q ^ d
    let L := A * Q ^ n
    let K := E * T * u
    let S := C * A ^ d * E * u
    let H := C * A ^ d * u
    let N := (K + 1) * (L + 1) ^ d
    ∀ (m s k : Fin N → ℕ) (nu ell : Fin N → Fin d → ℕ),
      (quantLogJetArithmeticMatrix alpha a pivot H m s k nu ell).det ≠ 0 →
      (∀ j, k j ≤ K) → (∀ i, s i ≤ (d + 1) * S) → (∀ j t, ell j t ≤ L) →
      (∀ i, m i + ∑ j ∈ Finset.univ.erase pivot, nu i j ≤ (d + 1) * T) →
      Real.log N ≤ K →
      Real.exp (-(8 * (quantLogJetExponentialCost alpha E 1 +
        quantLogJetDenominatorCost alpha C + 4) * K)) < ‖quantLogFixedDefect alpha a‖ := by
  let d := n + 1
  let E := A ^ d
  let T := Q ^ d
  let L := A * Q ^ n
  let K := E * T * u
  let S := C * A ^ d * E * u
  let H := C * A ^ d * u
  let N := (K + 1) * (L + 1) ^ d
  let M := A * K
  dsimp only
  intro m s k nu ell hdet hk hs hell horder hlog
  have hd : d - 1 = n := by simp [d]
  have hlogL' : Real.log (1 + 2 * ((A * Q ^ (d - 1) : ℕ) : ℝ)) ≤ u := by
    rwa [hd]
  obtain ⟨hHE, hHT, hLS, hTB, hTL⟩ :=
    quantLog_fixed_schedule_budgets d A Q C u hn hA hQA hQ hu hlogB hlogL'
  obtain ⟨-, -, -, -, -, hdim, -⟩ :=
    fixed_base_interpolation_integer_parameters d A Q C u hn hA hQA hQ hu
  have hApos : 0 < A := by omega
  have hQpos : 0 < Q := hApos.trans_le hQA
  have hL : 1 ≤ L := Nat.mul_pos hApos (Nat.pow_pos hQpos)
  have hK : 1 ≤ K := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hApos) (Nat.pow_pos hQpos)) hu
  have hH : 0 < H := Nat.mul_pos (Nat.mul_pos hC (Nat.pow_pos hApos)) hu
  have hN : 8 ≤ N := by
    have hdN : 4 ≤ 2 ^ d := by
      simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using
        Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 ≤ d from hn)
    have h₁ : 4 ≤ (L + 1) ^ d := hdN.trans (Nat.pow_le_pow_left (by omega) _)
    exact Nat.mul_le_mul (by omega : 2 ≤ K + 1) h₁
  have hM : 4 * (quantLogJetExponentialCost alpha E 1 + quantLogJetDenominatorCost alpha C + 4) *
      K ≤ (M : ℝ) * Real.log 2 := by
    calc
      _ ≤ ((A : ℝ) * Real.log 2) * K := mul_le_mul_of_nonneg_right hA_saving (Nat.cast_nonneg _)
      _ = _ := by dsimp [M]; push_cast; ring
  simp only [hd] at hLS hTL hdim
  exact quantLogJet_normalized_core alpha ha a pivot hap hLambda hpivot m s k nu ell hdet
    hH hL hK hHE hLS (heightCost := C) (Nat.cast_nonneg _) hB hHT hTB hTL
    hk hs hell horder hN hlog hdim hM

end Erdos269Proof

end

/- Inlined local module QuantLogGrowthMargin. -/
section


/-! Absorbing the logarithmic row costs in the interpolation saving. -/

namespace Erdos269Proof

open Filter Asymptotics

theorem eventually_fixed_base_growth_margin (n : ℕ) {C b ε : ℝ}
    (hC : 0 ≤ C) (hb : 0 ≤ b) (hε : 0 < ε) :
    ∀ᶠ A : ℝ in atTop, C * (1 + Real.log (1 + b * A ^ n)) ≤ ε * A := by
  have ho : (fun A : ℝ => 1 + Real.log (1 + b) + (n : ℝ) * Real.log A) =o[atTop] id :=
    (isLittleO_const_id_atTop (1 + Real.log (1 + b))).add
      (Real.isLittleO_log_id_atTop.const_mul_left (n : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ), (ho.const_mul_left C).bound hε] with A hA hsmall
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hA1 : 1 ≤ A ^ n := one_le_pow₀ hA
  have hlog : Real.log (1 + b * A ^ n) ≤ Real.log (1 + b) + (n : ℝ) * Real.log A := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity : (1 + b : ℝ) ≠ 0) (pow_ne_zero _ hApos.ne')]
    apply Real.log_le_log (by positivity)
    rw [add_mul, one_mul]
    exact add_le_add hA1 le_rfl
  calc
    C * (1 + Real.log (1 + b * A ^ n)) ≤ C * (1 + Real.log (1 + b) + n * Real.log A) := by
      apply mul_le_mul_of_nonneg_left _ hC
      linarith
    _ ≤ ‖C * (1 + Real.log (1 + b) + n * Real.log A)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ε * A := by simpa only [Pi.mul_apply, id, Real.norm_eq_abs, abs_of_nonneg hApos.le] using hsmall

theorem eventually_fixed_base_matrix_log_bound (L n : ℕ) :
    ∀ᶠ K : ℝ in atTop, Real.log ((K + 1) * ((L : ℝ) + 1) ^ n) ≤ K := by
  let D : ℝ := ((L : ℝ) + 1) ^ n
  have hD : 0 < D := by dsimp [D]; positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_fixed_base_growth_margin 1 (C := 1) (b := 2 * D) (ε := 1)
      (by norm_num) (by positivity) (by norm_num)] with K hK hbound
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have harg : (K + 1) * D ≤ 1 + (2 * D) * K := by nlinarith
  have hlog := Real.log_le_log (mul_pos (by linarith) hD) harg
  dsimp only [D] at hlog
  simp only [one_mul, pow_one] at hbound
  linarith

end Erdos269Proof

end

/- Inlined local module QuantLogNormalizedJetSaving. -/
section



/-! Choosing the Taylor order multiplier after fixing the additive and denominator costs. -/

namespace Erdos269Proof

open Filter

theorem eventually_quantLogJet_saving {n : ℕ} (alpha : Fin n → ℚ) (denCost : ℝ) :
    ∀ᶠ A : ℕ in atTop,
      4 * (quantLogJetExponentialCost alpha (A ^ n) 1 + denCost + 4) ≤
        (A : ℝ) * Real.log 2 := by
  let w := (n : ℝ) + 1
  let offsetTerm := Real.log 2 + (3 * w + 1) + w * (1 + 4 * quantLogFixedLogMass alpha) +
    denCost + 4
  let halfLog := Real.log 2 / 2
  have hhalf : 0 < halfLog := by
    dsimp [halfLog]
    exact half_pos (Real.log_pos (by norm_num))
  have hconst : ∀ᶠ A : ℝ in atTop, 4 * offsetTerm ≤ halfLog * A := by
    filter_upwards [eventually_ge_atTop (4 * offsetTerm / halfLog)] with A hA
    simpa only [mul_comm] using (div_le_iff₀ hhalf).mp hA
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hlog := eventually_fixed_base_growth_margin n (C := 4) (b := w) (ε := halfLog)
    (by norm_num) hw hhalf
  have hcombined : ∀ᶠ A : ℝ in atTop, 0 ≤ A ∧
      4 * (1 + Real.log (1 + w * A ^ n)) + 4 * offsetTerm ≤ A * Real.log 2 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), hconst, hlog] with A hA ha hb
    exact ⟨hA, by dsimp [halfLog] at ha hb; linarith⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hcombined] with A hA
  have harg : 0 < 1 + w * (A : ℝ) ^ n :=
    (add_pos_of_pos_of_nonneg) zero_lt_one (mul_nonneg hw (pow_nonneg hA.1 _))
  have hsplit : Real.log (2 + 2 * w * ((A ^ n : ℕ) : ℝ)) =
      Real.log 2 + Real.log (1 + w * (A : ℝ) ^ n) := by
    rw [Nat.cast_pow, show 2 + 2 * w * (A : ℝ) ^ n = 2 * (1 + w * (A : ℝ) ^ n) by ring,
      Real.log_mul (by norm_num) harg.ne']
  unfold quantLogJetExponentialCost
  change 4 * (1 + Real.log (2 + 2 * w * ((A ^ n : ℕ) : ℝ)) + (3 * w + 1) +
    w * (1 + 4 * quantLogFixedLogMass alpha) + denCost + 4) ≤ _
  rw [hsplit]
  dsimp [offsetTerm] at hA
  linarith [hA.2]

end Erdos269Proof

end

/- Inlined local module QuantLogRationalOutsideBound. -/
section




/-! The inverse-polynomial bound outside the finite exceptional family. -/

namespace Erdos269Proof

open Filter Finset

theorem quantLogFixedDefect_eq_rationalForm {n : ℕ} (α : Fin n → ℚ) (a : Fin n → ℤ) :
    quantLogFixedDefect α a = (quantLogRationalForm α a : ℂ) := by
  simp only [quantLogFixedDefect, quantLogFixedLogs, quantLogRationalForm, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_intCast]

theorem quantLogRationalOutside_bound {n : ℕ} (hn : 2 ≤ n + 1) (α : Fin (n + 1) → ℚ)
    (hα : QuantLogRationalIndependent α) :
    ∃ E : Set (Submodule ℚ (Fin (n + 1) → ℚ)), E.Finite ∧ (∀ U ∈ E, U ≠ ⊤) ∧
      ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ B : ℝ, 1 ≤ B → ∀ a : Fin (n + 1) → ℤ,
        (∀ i, |(a i : ℝ)| ≤ B) → a ≠ 0 → (∀ U ∈ E, (fun i => (a i : ℚ)) ∉ U) →
        c * B ^ (-κ) ≤ |quantLogRationalForm α a| := by
  classical
  let d := n + 1
  let C := d ^ d * d ^ d * quantLogMultiplicityConstant d + 1
  have hC : 1 ≤ C := by dsimp only [C]; omega
  have hCmargin : d ^ d * d ^ d * quantLogMultiplicityConstant d < C := Nat.lt_succ_self _
  obtain ⟨A, hAsave, hA⟩ := ((eventually_quantLogJet_saving α (quantLogJetDenominatorCost α C)).and
    (eventually_ge_atTop (4 * (d + 2)))).exists
  let Q := max A (C * A ^ (d + 1))
  have hQA : A ≤ Q := le_max_left _ _
  have hQ : C * A ^ (d + 1) ≤ Q := le_max_right _ _
  have hApos : 0 < A := by omega
  have hQpos : 0 < Q := hApos.trans_le hQA
  let T := Q ^ d
  let L := A * Q ^ n
  let K₀ := A ^ d * T
  have hT : 0 < T := Nat.pow_pos hQpos
  have hL : 0 < L := Nat.mul_pos hApos (Nat.pow_pos hQpos)
  have hK₀ : 0 < K₀ := Nat.mul_pos (Nat.pow_pos hApos) hT
  have hD : 0 < d * L := Nat.mul_pos (by omega) hL
  let charBound := (2 * d) ^ d * (quantLogMultiplicityConstant d * K₀ * (d * L) ^ d)
  let E := quantLogExceptionalCharacters d charBound
  let γ : ℝ := 8 * (quantLogJetExponentialCost α (A ^ d) 1 + quantLogJetDenominatorCost α C + 4)
  have hγ : 0 < γ := by
    unfold γ
    have hden := quantLogJetDenominatorCost_nonneg α (heightCost := (C : ℝ)) (by positivity)
    have hexp := quantLogJetExponentialCost_nonneg α (A ^ d) (by norm_num : (0 : ℝ) ≤ 1)
    positivity
  let κ : ℝ := γ * (K₀ : ℝ)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (eventually_fixed_base_matrix_log_bound L d)
  let logL := Real.log (1 + 2 * (L : ℝ))
  let large := d ^ d * quantLogMultiplicityConstant d * (d * L) ^ d
  let u₀ := 1 + large + ⌈logL⌉₊ + ⌈R⌉₊
  let c := Real.exp (-(κ * ((u₀ : ℝ) + 1)))
  have hκ : 0 < κ := mul_pos hγ (by exact_mod_cast hK₀)
  refine ⟨E, quantLogExceptionalCharacters_finite d charBound,
    (fun U => quantLogExceptionalCharacters_ne_top (U := U)), c, κ, Real.exp_pos _, hκ,
    fun B hB a hheight ha havoid => ?_⟩
  let u := u₀ + ⌈Real.log B⌉₊
  let K := K₀ * u
  let S := C * A ^ d * A ^ d * u
  let H := C * A ^ d * u
  let N := (K + 1) * (L + 1) ^ d
  have hu : 1 ≤ u := by dsimp only [u, u₀]; omega
  have hK : 0 < K := Nat.mul_pos hK₀ hu
  have huK : u ≤ K := Nat.le_mul_of_pos_left _ hK₀
  have huS : u ≤ S := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos hC (Nat.pow_pos hApos)) (Nat.pow_pos hApos))
  have hlarge : d ^ d * quantLogMultiplicityConstant d * (d * L) ^ d < S + 1 := by
    have h : large < u := by dsimp only [u, u₀]; omega
    exact h.trans_le (huS.trans (Nat.le_succ _))
  have hlogB : Real.log B ≤ (u : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (show ⌈Real.log B⌉₊ ≤ u by dsimp only [u]; omega))
  have hlogL : logL ≤ (u : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (show ⌈logL⌉₊ ≤ u by dsimp only [u, u₀]; omega))
  have hRK : R ≤ (K : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (show ⌈R⌉₊ ≤ K from (show ⌈R⌉₊ ≤ u by dsimp only [u, u₀]; omega).trans huK))
  have hlogN : Real.log N ≤ (K : ℝ) := by
    simpa only [N, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow] using hR (K : ℝ) hRK
  obtain ⟨pivot, _, hpiv⟩ := Finset.exists_max_image (univ : Finset (Fin d))
    (fun i => |(a i : ℝ)|) univ_nonempty
  have hpivot : ∀ i, |(a i : ℝ)| ≤ |(a pivot : ℝ)| := fun i => hpiv i (mem_univ _)
  have hap : a pivot ≠ 0 := by
    intro hp0
    apply ha
    funext i
    have hi := hpivot i
    rw [hp0, Int.cast_zero, abs_zero] at hi
    exact Int.cast_eq_zero.mp (abs_eq_zero.mp (le_antisymm hi (abs_nonneg _)))
  have hdefect : quantLogFixedDefect α a ≠ 0 := by
    rw [quantLogFixedDefect_eq_rationalForm]
    exact Complex.ofReal_ne_zero.mpr (fun hh => ha (hα.2 _ hh))
  obtain ⟨hTn, hTr⟩ := quantLogMultiplicityScheduleMargins hn hA hQA hQ hu hCmargin
  have hTn' : d ^ d * quantLogMultiplicityConstant d * K * (d * L) ^ d < T ^ d * S := hTn
  have hTr' : ∀ r ≤ d, d ^ d * quantLogMultiplicityConstant d * K * (d * L) ^ r < T ^ (r + 1) * S := hTr
  obtain ⟨m, s, k, ν, ℓ, hdet, hk, hs, hls, horder⟩ := quantLog_exists_nonzero_arithmetic_minor (H := H)
    hu hK huS hD hT hlarge hTn' hTr' α hα a pivot hap havoid
  have hs' : ∀ i, s i ≤ (d + 1) * S := fun i => by simpa only [Nat.add_comm d 1] using hs i
  have horder' : ∀ i, m i + ∑ j ∈ univ.erase pivot, ν i j ≤ (d + 1) * T := fun i => by
    simpa only [Nat.add_comm d 1] using horder i
  have hnorm := quantLogJet_integer_schedule_core α hα.1 a pivot hap hdefect hpivot A Q C u
    hn hA hQA hQ hC hu (hheight pivot) hlogB hlogL hAsave m s k ν ℓ hdet hk hs' hls horder' hlogN
  change Real.exp (-(γ * (K : ℝ))) < ‖quantLogFixedDefect α a‖ at hnorm
  rw [quantLogFixedDefect_eq_rationalForm, Complex.norm_real, Real.norm_eq_abs] at hnorm
  apply le_trans ?_ hnorm.le
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have huBd : (u : ℝ) ≤ (u₀ : ℝ) + Real.log B + 1 := by
    unfold u
    push_cast
    linarith [Nat.ceil_lt_add_one (Real.log_nonneg hB)]
  rw [Real.rpow_def_of_pos hBpos, show c = Real.exp (-(κ * ((u₀ : ℝ) + 1))) from rfl, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_left huBd hκ.le
  have hprod : γ * (K : ℝ) = κ * (u : ℝ) := by dsimp only [κ, K]; push_cast; ring
  rw [hprod]
  linarith only [hmul]



end Erdos269Proof

end

/- Inlined local module QuantLogSeparation. -/
section


/-! Fixed-base inverse-polynomial bounds for integer logarithmic forms. -/

namespace Erdos269Proof

open Finset

private theorem rationalSeparation_rank_one (α : Fin 1 → ℚ) (hα : QuantLogRationalIndependent α) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ QuantLogRationalSeparation α c κ := by
  have hlog : Real.log (α 0 : ℝ) ≠ 0 := by
    intro h
    have hz := hα.2 (fun _ => (1 : ℤ)) (by simp [quantLogRationalForm, h])
    have hz0 := congrFun hz (0 : Fin 1)
    norm_num at hz0
  let c := |Real.log (α 0 : ℝ)|
  have hc : 0 < c := abs_pos.mpr hlog
  refine ⟨c, 1, hc, zero_lt_one, fun B hB a _ ha => ?_⟩
  have ha0 : a 0 ≠ 0 := by
    intro h
    apply ha
    funext i
    fin_cases i
    exact h
  have h1 : 1 ≤ |(a 0 : ℝ)| := by
    have hn : 1 ≤ (a 0).natAbs := Int.natAbs_pos.mpr ha0
    have h : (1 : ℝ) ≤ ((a 0).natAbs : ℝ) := by exact_mod_cast hn
    simpa only [Nat.cast_natAbs, Int.cast_abs] using h
  have hB1 : B ^ (-(1 : ℝ)) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hB (by norm_num : -(1 : ℝ) ≤ 0)
  rw [quantLogRationalForm, Fin.sum_univ_one, abs_mul]
  exact (mul_le_of_le_one_right hc.le hB1).trans (le_mul_of_one_le_left hc.le h1)

theorem exists_quantLogRationalSeparation (n : ℕ) (α : Fin n → ℚ) (hα : QuantLogRationalIndependent α) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ QuantLogRationalSeparation α c κ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      exact ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ a _ ha => (ha (Subsingleton.elim a 0)).elim⟩
    | succ n =>
      by_cases hzero : n = 0
      · subst n
        exact rationalSeparation_rank_one α hα
      · have hn : 2 ≤ n + 1 := by omega
        obtain ⟨E, hE, hproper, c, κ, hc, hκ, hout⟩ := quantLogRationalOutside_bound hn α hα
        obtain ⟨c', κ', hc', hκ', hin⟩ := quantLogRationalSeparation_on_finite_exceptional α hα E hE hproper ih
        refine ⟨min c c', max κ κ', lt_min hc hc', hκ.trans_le (le_max_left _ _), ?_⟩
        intro B hB a hheight ha
        by_cases hmem : ∃ U ∈ E, (fun i => (a i : ℚ)) ∈ U
        · exact (mul_le_mul (min_le_right _ _)
            (Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg (le_max_right _ _)))
            (by positivity) hc'.le).trans (hin B hB a hheight ha hmem)
        · have havoid : ∀ U ∈ E, (fun i => (a i : ℚ)) ∉ U := fun U hU haU => hmem ⟨U, hU, haU⟩
          exact (mul_le_mul (min_le_left _ _)
            (Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg (le_max_left _ _)))
            (by positivity) hc.le).trans (hout B hB a hheight ha havoid)

/-- Fixed distinct primes have a uniform inverse-polynomial separation for nonzero integer log forms. -/
theorem exists_primeLogSeparation {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hpInj : Function.Injective p) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ PrimeLogSeparation p c κ := by
  classical
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let q : Fin n → ℕ := p ∘ e.symm
  let α : Fin n → ℚ := fun i => q i
  have hprime j : (q j).Prime := hp (e.symm j)
  have hform (a : Fin n → ℤ) : quantLogRationalForm α a = primeLogForm q a := by
    simp only [quantLogRationalForm, primeLogForm, α, Rat.cast_natCast]
  have hα : QuantLogRationalIndependent α := by
    constructor
    · intro i
      change (0 : ℚ) < (q i : ℚ)
      exact_mod_cast (hprime i).pos
    · intro a ha
      rw [hform] at ha
      funext i
      exact prime_log_int_relation q hprime (hpInj.comp e.symm.injective) a ha i
  obtain ⟨c, κ, hc, hκ, hsep⟩ := exists_quantLogRationalSeparation n α hα
  refine ⟨c, κ, hc, hκ, fun B hB a hheight ⟨i, hi⟩ => ?_⟩
  let b : Fin n → ℤ := a ∘ e.symm
  have hheight' : ∀ j, |(b j : ℝ)| ≤ B := fun j => hheight (e.symm j)
  have hb : b ≠ 0 := by
    intro hb0
    have hh := congrFun hb0 (e i)
    exact hi (by simpa only [b, Function.comp_apply, e.symm_apply_apply, Pi.zero_apply] using hh)
  have hbound := hsep B hB b hheight' hb
  rw [hform] at hbound
  have hsum : primeLogForm q b = primeLogForm p a := by
    unfold primeLogForm
    exact e.symm.sum_comp (fun j => (a j : ℝ) * Real.log (p j))
  rwa [hsum] at hbound




end Erdos269Proof

end

/- Inlined local module QuantLogTransfers. -/
section


/-! Multiplicative and reciprocal formulations of fixed-prime separation. -/

namespace Erdos269Proof

open Filter
open scoped Topology

def PrimePowerSeparation {ι : Type*} [Fintype ι] (p : ι → ℕ) (c κ : ℝ) : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∀ a : ι → ℤ, (∀ i, |(a i : ℝ)| ≤ B) →
    (∏ i, (p i : ℝ) ^ a i) ≠ 1 → c * B ^ (-κ) ≤ |(∏ i, (p i : ℝ) ^ a i) - 1|

theorem primeLogSeparation_of_primePowerSeparation {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {c κ : ℝ} (hκ : 0 ≤ κ)
    (hsep : PrimePowerSeparation p c κ) : PrimeLogSeparation p (min (c / 2) 1) κ := by
  intro B hB a ha hnonzero
  have hlog := primeLogForm_ne_zero hp hinj hnonzero
  have hexp := exp_primeLogForm (fun i => (hp i).pos) a
  have hprod : (∏ i, (p i : ℝ) ^ a i) ≠ 1 := by
    rw [← hexp, ← Real.exp_zero]
    exact Real.exp_injective.ne hlog
  have hx := hsep B hB a ha hprod
  rw [← hexp] at hx
  have hB₀ : 0 ≤ B := by linarith
  have hBκ : B ^ (-κ) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hB (neg_nonpos.mpr hκ)
  by_cases hsmall : |primeLogForm p a| ≤ 1
  · calc
      min (c / 2) 1 * B ^ (-κ) ≤ c / 2 * B ^ (-κ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hB₀ _)
      _ ≤ |primeLogForm p a| := by
        linarith [hx.trans (Real.abs_exp_sub_one_le hsmall)]
  · calc
      min (c / 2) 1 * B ^ (-κ) ≤ 1 * B ^ (-κ) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hB₀ _)
      _ ≤ |primeLogForm p a| := by rw [one_mul]; exact hBκ.trans (le_of_not_ge hsmall)

private theorem min_abs_div_two_le_abs_exp_sub_one (x : ℝ) :
    min |x| 1 / 2 ≤ |Real.exp x - 1| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx))]
    linarith [min_le_left x (1 : ℝ), Real.add_one_le_exp x]
  · have hneg : 0 ≤ -x := by linarith
    have hpos : 0 < 1 + (-x) := by linarith
    have he : Real.exp x ≤ 1 / (1 + (-x)) := by
      have h := inv_anti₀ hpos (show 1 + (-x) ≤ Real.exp (-x) by
        linarith [Real.add_one_le_exp (-x)])
      simpa only [one_div, ← Real.exp_neg, neg_neg] using h
    rw [abs_of_neg (lt_of_not_ge hx), abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
    suffices min (-x) 1 / 2 ≤ (-x) / (1 + (-x)) by
      have heq : (-x) / (1 + (-x)) = 1 - 1 / (1 + (-x)) := by
        rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hpos.ne']
        ring
      rw [heq] at this
      linarith
    apply (le_div_iff₀ hpos).mpr
    rcases le_or_gt (-x) 1 with h | h
    · rw [min_eq_left h]
      nlinarith [mul_nonneg hneg (sub_nonneg.mpr h)]
    · rw [min_eq_right h.le]
      linarith

theorem primePowerSeparation_of_primeLogSeparation {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, 0 < p i) {c κ : ℝ} (hκ : 0 ≤ κ)
    (hsep : PrimeLogSeparation p c κ) : PrimePowerSeparation p (min c 1 / 2) κ := by
  intro B hB a ha hprod
  have hnonzero : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact hprod (by simp [h])
  have hforms := hsep B hB a ha hnonzero
  have hB₀ : 0 ≤ B := by linarith
  have hBκ : B ^ (-κ) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hB (neg_nonpos.mpr hκ)
  have hmin : min c 1 * B ^ (-κ) ≤ min |primeLogForm p a| 1 := by
    apply le_min
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hB₀ _)).trans hforms
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hB₀ _)).trans
        (by simpa only [one_mul] using hBκ)
  calc
    (min c 1 / 2) * B ^ (-κ) = (min c 1 * B ^ (-κ)) / 2 := by ring
    _ ≤ min |primeLogForm p a| 1 / 2 := div_le_div_of_nonneg_right hmin (by norm_num)
    _ ≤ _ := by rw [← exp_primeLogForm hp a]; exact min_abs_div_two_le_abs_exp_sub_one _

theorem primeLogSeparation_exists_iff_primePowerSeparation_exists {ι : Type*} [Fintype ι]
    {p : ι → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    (∃ c κ : ℝ, 0 < c ∧ 2 ≤ κ ∧ PrimeLogSeparation p c κ) ↔
      (∃ c κ : ℝ, 0 < c ∧ 2 ≤ κ ∧ PrimePowerSeparation p c κ) := by
  constructor
  · rintro ⟨c, κ, hc, hκ, hsep⟩
    exact ⟨_, κ, div_pos (lt_min hc zero_lt_one) (by norm_num), hκ,
      primePowerSeparation_of_primeLogSeparation (fun i => (hp i).pos) (by linarith) hsep⟩
  · rintro ⟨c, κ, hc, hκ, hsep⟩
    exact ⟨_, κ, lt_min (div_pos hc (by norm_num)) zero_lt_one, hκ,
      primeLogSeparation_of_primePowerSeparation hp hinj (by linarith) hsep⟩

theorem primeLogSeparation_of_exp_lower_bound {ι : Type*} [Fintype ι] {p : ι → ℕ}
    {κ : ℝ} (h : ∀ B : ℝ, 1 ≤ B → ∀ a : ι → ℤ, (∀ i, |(a i : ℝ)| ≤ B) →
      primeLogForm p a ≠ 0 → Real.exp (-κ * (1 + Real.log B)) ≤ |primeLogForm p a|)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    PrimeLogSeparation p (Real.exp (-κ)) κ := by
  intro B hB a ha hnonzero
  have hB₀ : 0 < B := by linarith
  calc
    Real.exp (-κ) * B ^ (-κ) = Real.exp (-κ * (1 + Real.log B)) := by
      rw [Real.rpow_def_of_pos hB₀, ← Real.exp_add]
      congr 1
      ring
    _ ≤ |primeLogForm p a| := h B hB a ha (primeLogForm_ne_zero hp hinj hnonzero)

theorem PrimeLogSeparation.eventually_lower_bound {ι : Type*} [Fintype ι] {p : ι → ℕ}
    {c κ ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hsep : PrimeLogSeparation p c κ) :
    ∀ᶠ Y : ℝ in atTop, ∀ H : ℝ, 0 ≤ H → ∀ a : ι → ℤ,
      (∀ i, |(a i : ℝ)| ≤ Y ^ H) → (∃ i, a i ≠ 0) →
      Y ^ (-(H * κ + ε)) ≤ |primeLogForm p a| := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_neg_atTop hε).eventually (eventually_lt_nhds hc)] with Y hY hsmall
  intro H hH a ha hnonzero
  have hY₀ : 0 < Y := by linarith
  have hYH : 1 ≤ Y ^ H := Real.one_le_rpow hY hH
  calc
    Y ^ (-(H * κ + ε)) = Y ^ (-ε) * (Y ^ H) ^ (-κ) := by
      rw [← Real.rpow_mul hY₀.le, ← Real.rpow_add hY₀]
      congr 1
      ring
    _ ≤ c * (Y ^ H) ^ (-κ) :=
      mul_le_mul_of_nonneg_right hsmall.le (Real.rpow_nonneg (Real.rpow_nonneg hY₀.le H) _)
    _ ≤ |primeLogForm p a| := hsep _ hYH a ha hnonzero

theorem PrimeLogSeparation.two_coordinate_reciprocal {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) {c κ : ℝ} (hc : 0 < c) (hsep : PrimeLogSeparation p c κ) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ i j : ι, i ≠ j → ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
      c' * (1 + |(a : ℝ)| + |(b : ℝ)|) ^ (-κ) ≤
        |(a : ℝ) * (Real.log (p i))⁻¹ + (b : ℝ) * (Real.log (p j))⁻¹| := by
  classical
  have hpLog (i : ι) : 0 < Real.log (p i) := Real.log_pos (by exact_mod_cast (hp i).one_lt)
  let L : ℝ := 1 + ∑ i, Real.log (p i)
  have hL : 0 < L := by
    have hs : 0 ≤ ∑ i, Real.log (p i) := Finset.sum_nonneg (fun i _ => (hpLog i).le)
    dsimp [L]
    linarith
  have hupper (i : ι) : Real.log (p i) ≤ L := by
    have hi := Finset.single_le_sum
      (f := fun j => Real.log (p j)) (fun j _ => (hpLog j).le) (Finset.mem_univ i)
    dsimp [L]
    linarith
  refine ⟨c / L ^ 2, div_pos hc (pow_pos hL 2), ?_⟩
  intro i j hij a b hab
  let z : ι → ℤ := fun k => (if k = j then a else 0) + (if k = i then b else 0)
  have hji := Ne.symm hij
  have hzj : z j = a := by simp [z, hji]
  have hzi : z i = b := by simp [z, hij]
  have hz (k : ι) : |(z k : ℝ)| ≤ 1 + |(a : ℝ)| + |(b : ℝ)| := by
    rcases eq_or_ne k i with rfl | hki
    · rw [hzi]
      linarith [abs_nonneg (a : ℝ)]
    rcases eq_or_ne k j with rfl | hkj
    · rw [hzj]
      linarith [abs_nonneg (b : ℝ)]
    · simp [z, hki, hkj]
      linarith [abs_nonneg (a : ℝ), abs_nonneg (b : ℝ)]
  have hnonzero : ∃ k, z k ≠ 0 := by
    rcases hab with ha | hb
    · exact ⟨j, by rwa [hzj]⟩
    · exact ⟨i, by rwa [hzi]⟩
  have hform : primeLogForm p z =
      (a : ℝ) * Real.log (p j) + (b : ℝ) * Real.log (p i) := by
    simp only [primeLogForm, z, Int.cast_add, add_mul, Finset.sum_add_distrib]
    simp [apply_ite]
  let B : ℝ := 1 + |(a : ℝ)| + |(b : ℝ)|
  let value : ℝ := (a : ℝ) * (Real.log (p i))⁻¹ + (b : ℝ) * (Real.log (p j))⁻¹
  have hB : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg (a : ℝ), abs_nonneg (b : ℝ)]
  have hbound := hsep B hB z hz hnonzero
  have hprod : 0 ≤ Real.log (p i) * Real.log (p j) := mul_nonneg (hpLog i).le (hpLog j).le
  have hval : primeLogForm p z = (Real.log (p i) * Real.log (p j)) * value := by
    rw [hform]
    dsimp [value]
    field_simp [(hpLog i).ne', (hpLog j).ne']
  rw [hval, abs_mul, abs_of_nonneg hprod] at hbound
  have hL2 : Real.log (p i) * Real.log (p j) ≤ L ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (hupper i) (hupper j) (hpLog j).le hL.le
  change c / L ^ 2 * B ^ (-κ) ≤ |value|
  have hscale := hbound.trans (mul_le_mul_of_nonneg_right hL2 (abs_nonneg value))
  calc
    c / L ^ 2 * B ^ (-κ) = (c * B ^ (-κ)) / L ^ 2 := by ring
    _ ≤ |value| := (div_le_iff₀ (pow_pos hL 2)).mpr (by simpa only [mul_comm (L ^ 2)] using hscale)

end Erdos269Proof

end

/- Inlined local module ContinuedFractionIntegers. -/
section




/-! Integral continuants and nontermination for an irrational real input. -/

namespace Erdos269Proof

open GenContFract

theorem continuedFraction_contsAux_integral (θ : ℝ) (n : ℕ) :
    ∃ c : GenContFract.Pair ℤ,
      (GenContFract.of θ).contsAux n = c.map (fun z : ℤ => (z : ℝ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with (_ | _ | n)
    · exact ⟨⟨1, 0⟩, by simp [contsAux, Pair.map]⟩
    · exact ⟨⟨⌊θ⌋, 1⟩, by simp [contsAux, Pair.map]⟩
    · obtain ⟨pred, hpred⟩ := ih (n + 1) (by omega)
      cases hs : (GenContFract.of θ).s.get? n with
      | none =>
        refine ⟨pred, ?_⟩
        have hstable : (GenContFract.of θ).contsAux (n + 2) =
            (GenContFract.of θ).contsAux (n + 1) :=
          contsAux_stable_of_terminated (Nat.le_succ _) hs
        exact hstable.trans hpred
      | some gp =>
        obtain ⟨ppred, hppred⟩ := ih n (by omega)
        obtain ⟨ha, z, hb⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hs
        refine ⟨⟨z * pred.a + ppred.a, z * pred.b + ppred.b⟩, ?_⟩
        rw [contsAux_recurrence hs hppred hpred, ha, hb]
        cases pred
        cases ppred
        simp [nextConts, nextNum, nextDen, Pair.map]

theorem continuedFraction_integral (θ : ℝ) (n : ℕ) :
    ∃ num den : ℤ, (GenContFract.of θ).nums n = num ∧
      (GenContFract.of θ).dens n = den := by
  obtain ⟨⟨num, den⟩, h⟩ := continuedFraction_contsAux_integral θ (n + 1)
  refine ⟨num, den, ?_, ?_⟩ <;>
    simp only [num_eq_conts_a, den_eq_conts_b, nth_cont_eq_succ_nth_contAux, h, Pair.map]

theorem continuedFraction_not_terminated {θ : ℝ} (hθ : Irrational θ) (n : ℕ) :
    ¬ (GenContFract.of θ).TerminatedAt n := by
  intro hn
  obtain ⟨q, hq⟩ := GenContFract.exists_rat_eq_of_terminates
    (show (GenContFract.of θ).Terminates from ⟨n, hn⟩)
  exact hθ ⟨q, hq.symm⟩

theorem continuedFraction_den_pos {θ : ℝ} (hθ : Irrational θ) (n : ℕ) :
    0 < (GenContFract.of θ).dens n := by
  have hf := GenContFract.succ_nth_fib_le_of_nth_den
    (v := θ) (n := n) (Or.inr (continuedFraction_not_terminated hθ (n - 1)))
  exact lt_of_lt_of_le (by exact_mod_cast (Nat.fib_pos.mpr (Nat.succ_pos n))) hf

end Erdos269Proof

end

/- Inlined local module RotationDiscrepancyConvergents. -/
section






/-! A convergent on either side of a real denominator cutoff. -/

namespace Erdos269Proof

open GenContFract

/-- A polynomial lower bound for all integer approximations to a fixed rotation. -/
def RotationFiniteType (θ : ℝ) (κ : ℕ) (c : ℝ) : Prop :=
  0 < c ∧ ∀ (q : ℕ), 0 < q → ∀ p : ℤ, c ≤ |(q : ℝ) * θ - p| * (q : ℝ) ^ κ

theorem RotationFiniteType.ratioIrrational {θ c : ℝ} {κ : ℕ}
    (h : RotationFiniteType θ κ c) : Irrational θ := by
  rintro ⟨r, hr⟩
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have he : (r.den : ℝ) * θ = r.num := by
    rw [← hr, Rat.cast_def]
    field_simp
  simpa [he, h.1.not_ge] using h.2 r.den r.den_pos r.num

theorem continuedFraction_at_cutoff {θ R : ℝ} (hθ : Irrational θ) (hR : 1 ≤ R) :
    ∃ (q Q : ℕ) (p a b : ℤ), 0 < q ∧ (q : ℝ) ≤ R ∧ R < Q ∧
      a * p + b * (q : ℤ) = 1 ∧
      |θ - (p : ℝ) / q| ≤ 1 / ((q : ℝ) * Q) := by
  classical
  let g := GenContFract.of θ
  have hg : ∃ n, R < g.dens n := by
    obtain ⟨m, hm⟩ := exists_nat_gt R
    refine ⟨m + 5, hm.trans_le ?_⟩
    have hf := GenContFract.succ_nth_fib_le_of_nth_den (v := θ) (n := m + 5)
      (Or.inr (continuedFraction_not_terminated hθ (m + 5 - 1)))
    have hm' : m ≤ Nat.fib (m + 5 + 1) :=
      (by omega : m ≤ m + 5 + 1).trans (Nat.le_fib_self (by omega))
    exact (by exact_mod_cast hm' : (m : ℝ) ≤ Nat.fib (m + 5 + 1)).trans hf
  let n := Nat.find hg - 1
  have hzero : g.dens 0 = 1 := zeroth_den_eq_one
  have hnext : n + 1 = Nat.find hg := by
    have hspec := Nat.find_spec hg
    have hfind : Nat.find hg ≠ 0 := by
      intro h
      rw [h, hzero] at hspec
      exact (not_lt_of_ge hR) hspec
    dsimp [n]
    omega
  have hprev : g.dens n ≤ R := le_of_not_gt (Nat.find_min hg (by omega : n < Nat.find hg))
  have hroll : R < g.dens (n + 1) := hnext ▸ Nat.find_spec hg
  obtain ⟨p, d, hp, hd⟩ := continuedFraction_integral θ n
  obtain ⟨p', D, hp', hD⟩ := continuedFraction_integral θ (n + 1)
  have hd₀ : 0 < d := by exact_mod_cast (hd ▸ continuedFraction_den_pos hθ n)
  have hD₀ : 0 < D := by exact_mod_cast (hD ▸ continuedFraction_den_pos hθ (n + 1))
  let q := d.toNat
  let Q := D.toNat
  have hqZ : (q : ℤ) = d := Int.natCast_toNat_eq_self.mpr hd₀.le
  have hQZ : (Q : ℤ) = D := Int.natCast_toNat_eq_self.mpr hD₀.le
  have hq : g.dens n = (q : ℝ) := by rw [hd]; exact_mod_cast hqZ.symm
  have hQ : g.dens (n + 1) = (Q : ℝ) := by rw [hD]; exact_mod_cast hQZ.symm
  have hqpos : 0 < q := by exact_mod_cast (show (0 : ℤ) < q by rw [hqZ]; exact hd₀)
  have hdet := (SimpContFract.of θ).determinant (continuedFraction_not_terminated hθ n)
  change g.nums n * g.dens (n + 1) - g.dens n * g.nums (n + 1) = (-1 : ℝ) ^ (n + 1) at hdet
  rw [hp, hp', hq, hQ] at hdet
  have hz : p * (Q : ℤ) - (q : ℤ) * p' = (-1 : ℤ) ^ (n + 1) := by exact_mod_cast hdet
  let s : ℤ := (-1) ^ (n + 1)
  have hs : s * s = 1 := by dsimp [s]; rw [← mul_pow]; norm_num
  have hab : (s * Q) * p + (-s * p') * q = 1 := calc
    _ = s * (p * Q - q * p') := by ring
    _ = 1 := by rw [hz]; exact hs
  refine ⟨q, Q, p, s * Q, -s * p', hqpos, ?_, ?_, hab, ?_⟩
  · simpa only [hq] using hprev
  · simpa only [hQ] using hroll
  · have herr := GenContFract.abs_sub_convs_le (continuedFraction_not_terminated hθ n)
    change |θ - g.convs n| ≤ 1 / (g.dens n * g.dens (n + 1)) at herr
    rwa [conv_eq_num_div_den, hp, hq, hQ] at herr

theorem rotation_grid_at_cutoff {θ c R : ℝ} {κ : ℕ}
    (h : RotationFiniteType θ κ c) (hR : 1 ≤ R) :
    ∃ (q : ℕ) (p a b : ℤ), 0 < q ∧ (q : ℝ) ≤ R ∧
      a * p + b * (q : ℤ) = 1 ∧
      |θ - (p : ℝ) / q| ≤ 1 / ((q : ℝ) * q) ∧
      c * R ≤ (q : ℝ) ^ κ := by
  obtain ⟨q, Q, p, a, b, hq, hqR, hRQ, hab, herr⟩ := continuedFraction_at_cutoff h.ratioIrrational hR
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hq
  have hQ₀ : 0 < (Q : ℝ) := (zero_lt_one.trans_le hR).trans hRQ
  have hscaled : |(q : ℝ) * θ - p| * (Q : ℝ) ≤ 1 := by
    have he : |(q : ℝ) * θ - p| = (q : ℝ) * |θ - (p : ℝ) / q| := by
      rw [← abs_of_pos hq₀, ← abs_mul, abs_of_pos hq₀]
      congr 1
      field_simp
    rw [he, mul_comm (q : ℝ), mul_assoc]
    exact (le_div_iff₀ (mul_pos hq₀ hQ₀)).mp herr
  have hgrowth : c * R ≤ (q : ℝ) ^ κ := calc
    c * R ≤ c * (Q : ℝ) := mul_le_mul_of_nonneg_left hRQ.le h.1.le
    _ ≤ (|(q : ℝ) * θ - p| * (q : ℝ) ^ κ) * (Q : ℝ) :=
      mul_le_mul_of_nonneg_right (h.2 q hq p) hQ₀.le
    _ = (|(q : ℝ) * θ - p| * (Q : ℝ)) * (q : ℝ) ^ κ := by ring
    _ ≤ 1 * (q : ℝ) ^ κ := mul_le_mul_of_nonneg_right hscaled (pow_nonneg hq₀.le _)
    _ = (q : ℝ) ^ κ := one_mul _
  refine ⟨q, p, a, b, hq, hqR, hab, herr.trans ?_, hgrowth⟩
  apply one_div_le_one_div_of_le (mul_pos hq₀ hq₀)
  exact mul_le_mul_of_nonneg_left (hqR.trans hRQ.le) hq₀.le

end Erdos269Proof

end

/- Inlined local module StrictAsymptoticLogSeparation. -/
section



/-! Fixed-prime logarithmic separation gives the normalization for the rotation estimates. -/

namespace Erdos269Proof

open scoped BigOperators Classical

theorem rotationFiniteType_of_primeLogSeparation {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) {c κ : ℝ} (hc : 0 < c)
    (hsep : PrimeLogSeparation p c κ) {i j : ι} (hij : i ≠ j) :
    ∃ d : ℝ, RotationFiniteType (Real.log (p i) / Real.log (p j)) (max 1 ⌈κ⌉₊) d := by
  classical
  let θ := Real.log (p i) / Real.log (p j)
  let L := Real.log (p j)
  let M := 1 + |θ|
  let k := max 1 ⌈κ⌉₊
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (hp j).one_lt)
  have hM : 1 ≤ M := le_add_of_nonneg_right (abs_nonneg _)
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hκ : κ ≤ (k : ℝ) :=
    (Nat.le_ceil κ).trans (by exact_mod_cast (le_max_right 1 ⌈κ⌉₊))
  let C := c * M ^ (-κ)
  have hC : 0 < C := mul_pos hc (Real.rpow_pos_of_pos hM₀ _)
  let d := min 1 (C / L)
  refine ⟨d, lt_min zero_lt_one (div_pos hC hL), ?_⟩
  intro m hm n
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : 0 < (m : ℝ) := zero_lt_one.trans_le hm₁
  let E := |(m : ℝ) * θ - n|
  change d ≤ E * (m : ℝ) ^ k
  by_cases hsmall : E < 1
  · let z : ι → ℤ := fun t => (if t = i then (m : ℤ) else 0) + (if t = j then -n else 0)
    have hzi : z i = (m : ℤ) := by simp [z, hij]
    have hzij : z j = -n := by simp [z, hij.symm]
    have hn : |(n : ℝ)| ≤ M * (m : ℝ) := by
      have haux : |(n : ℝ)| ≤ |(m : ℝ) * θ| + E := by
        have h := abs_sub_le (n : ℝ) ((m : ℝ) * θ) 0
        simpa only [sub_zero, abs_sub_comm (n : ℝ), E, add_comm] using h
      rw [abs_mul, abs_of_pos hm₀] at haux
      dsimp [M]
      nlinarith only [haux, hm₁, hsmall]
    have hz (t : ι) : |(z t : ℝ)| ≤ M * (m : ℝ) := by
      rcases eq_or_ne t i with (rfl | hti)
      · rw [hzi, Int.cast_natCast, abs_of_pos hm₀]
        exact le_mul_of_one_le_left hm₀.le hM
      rcases eq_or_ne t j with (rfl | htj)
      · simpa only [hzij, Int.cast_neg, abs_neg] using hn
      · simp only [z, hti, htj, ite_false, add_zero, Int.cast_zero, abs_zero]
        positivity
    have hnonzero : ∃ t, z t ≠ 0 := ⟨i, by rw [hzi]; exact_mod_cast hm.ne'⟩
    have hsum : primeLogForm p z = (m : ℝ) * Real.log (p i) - (n : ℝ) * L := by
      have hterm (t s : ι) (a : ℤ) :
          ((if t = s then a else 0 : ℤ) : ℝ) * Real.log (p t) =
          if t = s then (a : ℝ) * Real.log (p t) else 0 := by
        split <;> simp_all
      unfold primeLogForm
      simp only [z, Int.cast_add, add_mul, Finset.sum_add_distrib, hterm]
      simp [L, sub_eq_add_neg]
    have hform : |primeLogForm p z| = L * E := by
      rw [hsum, ← abs_of_pos hL, ← abs_mul, abs_of_pos hL]
      congr 1
      dsimp [θ, L]
      field_simp [show Real.log (p j) ≠ 0 from hL.ne']
    have hbound := hsep (M * (m : ℝ)) (one_le_mul_of_one_le_of_one_le hM hm₁) z hz hnonzero
    rw [Real.mul_rpow hM₀.le hm₀.le, ← mul_assoc, hform] at hbound
    change C * (m : ℝ) ^ (-κ) ≤ L * E at hbound
    have hmul : 1 ≤ (m : ℝ) ^ (-κ) * (m : ℝ) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hm₀]
      exact Real.one_le_rpow hm₁ (by linarith only [hκ])
    have hCK : C ≤ L * (E * (m : ℝ) ^ k) := calc
      C ≤ C * ((m : ℝ) ^ (-κ) * (m : ℝ) ^ k) := le_mul_of_one_le_right hC.le hmul
      _ = (C * (m : ℝ) ^ (-κ)) * (m : ℝ) ^ k := by ring
      _ ≤ (L * E) * (m : ℝ) ^ k := mul_le_mul_of_nonneg_right hbound (pow_nonneg hm₀.le _)
      _ = _ := by ring
    exact (min_le_right _ _).trans ((div_le_iff₀ hL).mpr (by simpa only [mul_comm L] using hCK))
  · exact (min_le_left _ _).trans
      (one_le_mul_of_one_le_of_one_le (le_of_not_gt hsmall) (one_le_pow₀ hm₁))

end Erdos269Proof

end

/- Inlined local module QuantLogSeparationApplications. -/
section





/-! Separation constants and thresholds for the logarithmic and reciprocal clock callers. -/

namespace Erdos269Proof

open Filter

theorem exists_primeLogSeparation_exponent_ge {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (κ₀ : ℝ) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ κ₀ ≤ κ ∧ PrimeLogSeparation p c κ := by
  obtain ⟨c, κ, hc, hκ, hsep⟩ := exists_primeLogSeparation hp hinj
  refine ⟨c, max κ κ₀, hc, hκ.trans_le (le_max_left _ _), le_max_right _ _, ?_⟩
  intro B hB a ha hnonzero
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg (le_max_left _ _))) hc.le).trans
      (hsep B hB a ha hnonzero)

theorem exists_primeLogSeparation_finset (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∃ c κ : ℝ, 0 < c ∧ 2 ≤ κ ∧ PrimeLogSeparation (fun p : P => (p : ℕ)) c κ := by
  obtain ⟨c, κ, hc, _, hκ, hsep⟩ := exists_primeLogSeparation_exponent_ge
    (fun p : P => hP p p.property) Subtype.val_injective 2
  exact ⟨c, κ, hc, hκ, hsep⟩

theorem exists_primeLogSeparation_with_reciprocals {r : ℕ} {p : Fin r → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ∃ c d κ : ℝ, 0 < c ∧ 0 < d ∧ 2 ≤ κ ∧ PrimeLogSeparation p c κ ∧
      TwoCoordinateSeparation (spectralReciprocals p) d κ := by
  obtain ⟨c, κ, hc, _, hκ, hsep⟩ := exists_primeLogSeparation_exponent_ge hp hinj 2
  obtain ⟨d, hd, hrecip⟩ := hsep.two_coordinate_reciprocal hp hc
  exact ⟨c, d, κ, hc, hd, hκ, hsep, hrecip⟩

theorem exists_primeLogSeparation_uniform_threshold {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {ε : ℝ} (hε : 0 < ε) :
    ∃ c κ Y₀ : ℝ, 0 < c ∧ 2 ≤ κ ∧ 1 ≤ Y₀ ∧ PrimeLogSeparation p c κ ∧
      ∀ Y ≥ Y₀, ∀ H : ℝ, 0 ≤ H → ∀ a : ι → ℤ,
        (∀ i, |(a i : ℝ)| ≤ Y ^ H) → (∃ i, a i ≠ 0) →
        Y ^ (-(H * κ + ε)) ≤ |primeLogForm p a| := by
  obtain ⟨c, κ, hc, _, hκ, hsep⟩ := exists_primeLogSeparation_exponent_ge hp hinj 2
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (hsep.eventually_lower_bound hc hε)
  refine ⟨c, κ, max Y₀ 1, hc, hκ, le_max_right _ _, hsep, fun Y hY => ?_⟩
  exact hY₀ Y ((le_max_left _ _).trans hY)

theorem exists_prime_rotationFiniteType {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ i j : ι, i ≠ j →
      ∃ c : ℝ, RotationFiniteType (Real.log (p i) / Real.log (p j)) k c := by
  obtain ⟨c, κ, hc, _, hsep⟩ := exists_primeLogSeparation hp hinj
  exact ⟨max 1 ⌈κ⌉₊, le_max_left _ _, fun _ _ hij =>
    rotationFiniteType_of_primeLogSeparation hp hc hsep hij⟩

end Erdos269Proof

end

/- Inlined local module SpectralPrimeMeshFrame. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Integer spectral frames with one lower bound for every model reciprocal speed. -/

namespace Erdos269Proof

open Filter Matrix

structure PrimeSpectralMeshFrame {r : ℕ} (v : Fin r → ℝ) (ref : Fin r)
    (X h H τ ℓ μ g c : ℝ) where
  modeCount : ℕ
  modeCount_le : modeCount ≤ r - 3
  modes : Matrix (Fin modeCount) (Fin r) ℤ
  mode_small : ∀ j, spectralMode v (X ^ h) (X ^ (-τ - ℓ)) (modes.row j)
  mode_span : spectralSpan v (X ^ H) (X ^ (-τ + ℓ)) =
    Submodule.span ℚ (Set.range fun j => spectralIntCast (modes.row j))
  dimension : ℕ
  dimension_ge : 3 ≤ dimension
  columns : Matrix (Fin r) (Fin dimension) ℤ
  columns_injective : Function.Injective columns.mulVec
  columns_span : integerColumnSpace columns = meshModeKernel modes
  columnHeight : ℝ
  columnHeight_nonneg : 0 ≤ columnHeight
  columnHeight_bound : ∀ i j, |(columns i j : ℝ)| ≤ columnHeight
  gramBound : meshGramDetBound r dimension columnHeight ≤ X ^ g
  extensionBound : meshExtensionBound r dimension columnHeight ≤ X ^ g
  speed : integerColumnSpace columns
  speed_close : ∀ i, |v i - (speed : EuclideanSpace ℝ (Fin r)) i| ≤ X ^ (g - τ - ℓ)
  error_le : X ^ (g - τ - ℓ) ≤ c
  speed_ge : ∀ i, c ≤ (speed : EuclideanSpace ℝ (Fin r)) i
  reference_time_speed : meshReferenceTime (integerColumnSpace columns) speed ref speed = 1
  reference_time_bound :
    ‖meshReferenceTime (integerColumnSpace columns) speed ref‖ + 1 +
      ‖meshReferenceTime (integerColumnSpace columns) speed ref‖ * ‖speed‖ ≤ X ^ μ
  card_bound : (r : ℝ) ≤ X ^ μ
  two_bound : (2 : ℝ) ≤ X ^ μ

theorem eventually_prime_spectral_mesh_frame {r : ℕ} (hr : 3 ≤ r)
    (p : Fin r → ℕ) (hp : ∀ i, (p i).Prime) (ref : Fin r) :
    ∃ c : ℝ, 0 < c ∧ ∃ d : ℕ, ∀ h H τ ℓ μ : ℝ, 0 ≤ h → 0 < μ →
      let v := spectralReciprocals p
      let g := h * d + μ
      g - τ - ℓ < 0 →
      ∀ᶠ X : ℝ in atTop,
        spectralSpan v (X ^ h) (X ^ (-τ - ℓ)) = spectralSpan v (X ^ H) (X ^ (-τ + ℓ)) →
        Module.finrank ℚ (spectralSpan v (X ^ h) (X ^ (-τ - ℓ))) ≤ r - 3 →
        Nonempty (PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c) := by
  classical
  let v : Fin r → ℝ := spectralReciprocals p
  have hvpos (i : Fin r) : 0 < v i :=
    inv_pos.mpr (Real.log_pos (by exact_mod_cast (hp i).one_lt))
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin r)) v ⟨ref, by simp⟩
  let c := v i₀ / 2
  have hc : 0 < c := half_pos (hvpos i₀)
  have hcv (i : Fin r) : 2 * c ≤ v i := by
    have h := hmin i (Finset.mem_univ i)
    dsimp only [c]
    linarith only [h]
  let ve : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 v
  obtain ⟨d, hd⟩ := eventually_uniform_spectral_mesh_data hr ve ref hc (hcv ref)
  refine ⟨c, hc, d, ?_⟩
  intro h H τ ℓ μ hh hμ
  dsimp only
  intro herr
  filter_upwards [hd h H τ ℓ μ hh hμ herr] with X hdata
  intro hspan hrank
  obtain ⟨m, hm, A, hA, hAspan, s, hs, D, hD, hW, B, hB, hDB,
    hGram, hExtend, u, hu, herror, ht, hnorm, hcard, htwo⟩ := hdata hspan hrank
  have hpositive (i : Fin r) : c ≤ (u : EuclideanSpace ℝ (Fin r)) i := by
    have h := (abs_le.mp (hu i)).2.trans herror
    change v i - (u : EuclideanSpace ℝ (Fin r)) i ≤ c at h
    linarith only [h, hcv i]
  exact ⟨⟨m, hm, A, hA, hAspan, s, hs, D, hD, hW, B, hB, hDB, hGram, hExtend, u,
    hu, herror, hpositive, ht, hnorm, hcard, htwo⟩⟩

end Erdos269Proof

end

/- Inlined local module SpectralPrimeReservedMesh. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Reserve the lower heights for every grid center, then choose a recurring plateau. -/

namespace Erdos269Proof

open Filter

theorem prime_spectral_reserved_mesh {r : ℕ} (hr : 3 ≤ r) (p : Fin r → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (htriple : r = 3 → LinearIndependent ℚ (spectralReciprocals p)) (ref : Fin r) :
    ∃ (cLog κ cSpeed : ℝ) (d : ℕ),
      0 < cLog ∧ 2 ≤ κ ∧ PrimeLogSeparation p cLog κ ∧ 0 < cSpeed ∧
      ∀ cap : ℝ → Fin (r * r + 1) → ℝ, (∀ H > 0, ∀ j, 0 < cap H j) →
        ∃ (height : ℕ → ℝ) (i : Fin (r - 1)) (j : Fin (r * r + 1)),
          StrictMono height ∧ 0 < height 0 ∧
          (∀ k < r - 1, ∀ j', height k ≤ cap (height (k + 1)) j') ∧
          let h := height i
          let H := height (i + 1)
          let τ := spectralGridCenter r j
          let ℓ := spectralGridHalfWidth r
          1 / 4 ≤ τ - ℓ ∧ τ + ℓ ≤ 3 / 4 ∧
          ∀ μ : ℝ, 0 < μ → h * d + μ - τ - ℓ < 0 →
            ∃ᶠ n : ℕ in atTop,
              Nonempty (PrimeSpectralMeshFrame (spectralReciprocals p) ref
                (spectralDyadic n) h H τ ℓ μ (h * d + μ) cSpeed) := by
  obtain ⟨cLog, cRecip, κ, hcLog, hcRecip, hκ, hLogSep, hrecip⟩ :=
    exists_primeLogSeparation_with_reciprocals hp hinj
  obtain ⟨h₀, hh₀, hgrid⟩ := spectral_frequently_plateau_on_grid hr (spectralReciprocals p)
    (spectral_prime_annihilator_rank hr p hp hinj htriple) hcRecip (by linarith) hrecip
  obtain ⟨cSpeed, hcSpeed, d, hmesh⟩ := eventually_prime_spectral_mesh_frame hr p hp ref
  refine ⟨cLog, κ, cSpeed, d, hcLog, hκ, hLogSep, hcSpeed, fun cap hcap => ?_⟩
  let all := (Finset.univ : Finset (Fin (r * r + 1)))
  have hall : all.Nonempty := Finset.univ_nonempty
  let capAll (H : ℝ) : ℝ := all.inf' hall (cap H)
  have hcapAll (H : ℝ) (hH : 0 < H) : 0 < capAll H := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' hall (cap H)
    change 0 < all.inf' hall (cap H)
    rw [hj]
    exact hcap H hH j
  obtain ⟨height, hmono, hfirst, htop, hbudget⟩ :=
    exists_reserved_spectral_height_ladder (r - 1) hh₀ capAll hcapAll
  obtain ⟨i, j, hfreq⟩ := hgrid height hmono hfirst htop.le
  have hbud (k : ℕ) (hk : k < r - 1) (j' : Fin (r * r + 1)) :
      height k ≤ cap (height (k + 1)) j' :=
    (hbudget k hk).trans (Finset.inf'_le _ (Finset.mem_univ j'))
  obtain ⟨hτlo, hτhi⟩ := spectralGridCenter_bounds r j
  refine ⟨height, i, j, hmono, hfirst, hbud, hτlo, hτhi, ?_⟩
  let τ := spectralGridCenter r j
  let ℓ := spectralGridHalfWidth r
  let h := height i
  let H := height (i + 1)
  have hh : 0 ≤ h := hfirst.le.trans (hmono.monotone (Nat.zero_le _))
  intro μ hμ herr
  have hevent := spectralDyadic_tendsto.eventually (hmesh h H τ ℓ μ hh hμ herr)
  refine (hfreq.and_eventually hevent).mono ?_
  intro n hn
  have hneg₁ : -τ - ℓ = -(τ + ℓ) := by ring
  have hneg₂ : -τ + ℓ = -(τ - ℓ) := by ring
  exact hn.2 (by simpa only [hneg₁, hneg₂] using hn.1.1)
    (by
      rw [hneg₁]
      exact hn.1.2)

end Erdos269Proof

end

/- Inlined local module SpectralMeshMargins. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Strict scale margins with room for the phase model error. -/

namespace Erdos269Proof

theorem spectral_mesh_margins_exist {x H τ ℓ C aMax μMax : ℝ}
    (hH : x < H) (hℓ : x < ℓ) (hτ : 0 < τ) (hC : 0 ≤ C)
    (ha : 0 < aMax) (hμ : 0 < μMax) :
    ∃ a μ : ℝ, 0 < a ∧ a ≤ aMax ∧ 0 < μ ∧ μ ≤ μMax ∧
      let g := x + μ
      g - τ - ℓ < 0 ∧ g + τ * (C + 2) * a + μ < H ∧
      g + 6 * τ * a + μ < ℓ ∧
      2 * g + τ * (C + 2) * a + 3 * μ < 2 * ℓ ∧
      g + τ * C * a < ℓ := by
  let margin := min (H - x) (ℓ - x)
  let μ := min (margin / 16) (min aMax μMax)
  let D := 1 + τ * (C + 8)
  let a := μ / D
  have hmar : 0 < margin := lt_min (sub_pos.mpr hH) (sub_pos.mpr hℓ)
  have hμ₀ : 0 < μ := lt_min (by positivity) (lt_min ha hμ)
  have hμmar : μ ≤ margin / 16 := min_le_left _ _
  have hμa : μ ≤ aMax := (min_le_right _ _).trans (min_le_left _ _)
  have hμμ : μ ≤ μMax := (min_le_right _ _).trans (min_le_right _ _)
  have hD₁ : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg hτ.le (by linarith))
  have hD : 0 < D := zero_lt_one.trans_le hD₁
  have ha₀ : 0 < a := div_pos hμ₀ hD
  have haμ : a ≤ μ := div_le_self hμ₀.le hD₁
  have hprod {k : ℝ} (hk : k ≤ D) : k * a ≤ μ := by
    dsimp only [a]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hD).mpr
    rw [mul_comm μ D]
    exact mul_le_mul_of_nonneg_right hk hμ₀.le
  have hphase : τ * (C + 2) * a ≤ μ := hprod (by dsimp [D]; nlinarith)
  have htime : 6 * τ * a ≤ μ := hprod (by dsimp [D]; nlinarith [mul_nonneg hτ.le hC])
  have herr : τ * C * a ≤ μ := hprod (by dsimp [D]; nlinarith)
  have hmarginH : margin ≤ H - x := min_le_left _ _
  have hmarginℓ : margin ≤ ℓ - x := min_le_right _ _
  exact ⟨a, μ, ha₀, haμ.trans hμa, hμ₀, hμμ,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Erdos269Proof

end

/- Inlined local module SpectralMeshForcingPowers. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Power comparisons for forcing blocks, phase cells and short edges. -/

namespace Erdos269Proof

open Filter
open scoped Topology

theorem eventually_const_mul_rpow_lt (C : ℝ) {b c : ℝ} (h : b < c) :
    ∀ᶠ Y : ℝ in atTop, C * Y ^ b < Y ^ c := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_gt_atTop C)] with Y hY hpow
  calc
    C * Y ^ b < Y ^ (c - b) * Y ^ b :=
      mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hY _)
    _ = Y ^ c := by rw [← Real.rpow_add hY, sub_add_cancel]

theorem eventually_rpow_lt_const_mul (c₀ : ℝ) (hc₀ : 0 < c₀) {b c : ℝ} (h : b < c) :
    ∀ᶠ Y : ℝ in atTop, Y ^ b < c₀ * Y ^ c := by
  filter_upwards [eventually_const_mul_rpow_lt c₀⁻¹ h] with Y hY
  rwa [← inv_mul_lt_iff₀ hc₀]

theorem eventually_forcing_mesh_window {a C₀ cT cP M : ℝ}
    (ha : 0 < a) (ha' : 4 * a < 1) (hC₀ : 10 < C₀) (hcT : 0 < cT) (hcP : 0 < cP) :
    ∀ᶠ Y : ℝ in atTop, ∀ L P : ℝ,
      cT * Y ^ (1 - 3 * a) ≤ L → cP * Y ^ (-10 * a) ≤ P → P ≤ M →
      Y ^ (1 - 4 * a) ≤ L ∧ Y ^ (-C₀ * a) ≤ P ∧ P ≤ L := by
  have hphase : -C₀ * a < -10 * a := by nlinarith [mul_pos ha (sub_pos.mpr hC₀)]
  filter_upwards [eventually_rpow_lt_const_mul cT hcT (show 1 - 4 * a < 1 - 3 * a by linarith),
    eventually_rpow_lt_const_mul cP hcP hphase,
    (tendsto_rpow_atTop (show 0 < 1 - 4 * a by linarith)).eventually (eventually_ge_atTop M)]
    with Y ht hp hM
  intro L P hL hP hU
  exact ⟨ht.le.trans hL, hp.le.trans hP, hU.trans (hM.trans (ht.le.trans hL))⟩

theorem forcing_ball_radius_ge_cell {Y a ω β w b cW cB : ℝ}
    (hY : 1 ≤ Y) (hcW : 0 < cW) (hcB : 0 < cB)
    (hw : cW * Y ^ (-a - ω) ≤ w) (hb : cB * w * Y ^ (-β) ≤ b)
    (hmargin : a + ω + β ≤ 10 * a) :
    (cB * cW) * Y ^ (-10 * a) ≤ b := by
  have hy : 0 < Y := zero_lt_one.trans_le hY
  calc
    _ ≤ (cB * cW) * Y ^ (-a - ω - β) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (by linarith))
        (mul_nonneg hcB.le hcW.le)
    _ = (cB * (cW * Y ^ (-a - ω))) * Y ^ (-β) := by
      rw [sub_eq_add_neg, Real.rpow_add hy]; ring
    _ ≤ (cB * w) * Y ^ (-β) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hcB.le)
        (Real.rpow_nonneg hy.le _)
    _ ≤ _ := hb

theorem forcing_short_edge_scale {Y a Γ : ℝ} (hY : 0 < Y) (d : ℕ) :
    Y ^ (1 - 3 * a) * (Y ^ (-10 * a)) ^ d / Γ =
      (Y ^ (1 - 2 * a) * (Y ^ (-10 * a)) ^ d / Γ) * Y ^ (-a) := by
  rw [show 1 - 3 * a = (1 - 2 * a) + -a by ring, Real.rpow_add hY]
  ring

theorem forcing_phase_cell_exponent {Y a Γ : ℝ} (hY : 0 < Y) (d : ℕ) :
    Y ^ (1 - 2 * a) * (Y ^ (-10 * a)) ^ d / Γ =
      Y ^ (1 - (10 * (d : ℝ) + 2) * a) / Γ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hY.le, ← Real.rpow_add hY]
  congr 1
  congr 1
  ring

theorem forcing_mesh_scales_at_spectral_parameter {X τ a C₀ L P : ℝ}
    (hX : 0 < X)
    (hL : (X ^ τ) ^ (1 - 4 * a) ≤ L) (hP : (X ^ τ) ^ (-C₀ * a) ≤ P) :
    X ^ (τ * (1 - 4 * a)) ≤ L ∧ X ^ (-(τ * C₀ * a)) ≤ P := by
  rw [← Real.rpow_mul hX.le] at hL hP
  exact ⟨hL, by convert hP using 1; ring⟩

theorem forcing_curvature_exponent {r : ℕ} (hr : 3 ≤ r)
    {Y a θ ω β T b : ℝ} (hY : 0 < Y) (hT : Y ^ (1 - θ) ≤ T)
    (hb : Y ^ (-a - ω - β) ≤ b) :
    Y ^ ((r : ℝ) - 3 - a - (((r : ℝ) - 3) * θ + ω + β)) ≤ T ^ (r - 3) * b := by
  have hbase : 0 ≤ Y ^ (1 - θ) := Real.rpow_nonneg hY.le _
  have hcast : ((r - 3 : ℕ) : ℝ) = (r : ℝ) - 3 := by rw [Nat.cast_sub hr, Nat.cast_ofNat]
  calc
    _ = (Y ^ (1 - θ)) ^ (r - 3) * Y ^ (-a - ω - β) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY.le, ← Real.rpow_add hY, hcast]
      congr 1
      ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hbase hT _) hb (Real.rpow_nonneg hY.le _)
      (pow_nonneg (hbase.trans hT) _)

end Erdos269Proof

end

/- Inlined local module ChamberSigns. -/
section





namespace Erdos269Proof

theorem weak_scale_negative {β h horizontal scale : ℝ} (hβ : 0 < β) (hh : h ≤ -1)
    (hhor : |horizontal| ≤ β / 4) (hscale : |scale| ≤ β / 4) :
    horizontal + β * h + scale < 0 := by
  have hmul : β * h ≤ -β := by nlinarith
  have h1 := (abs_le.mp hhor).2
  have h2 := (abs_le.mp hscale).2
  linarith

theorem weak_scale_positive {β h horizontal scale : ℝ} (hβ : β < 0) (hh : h ≤ -1)
    (hhor : |horizontal| ≤ |β| / 4) (hscale : |scale| ≤ |β| / 4) :
    0 < horizontal + β * h + scale := by
  have hbabs : |β| = -β := abs_of_neg hβ
  have hmul : -β ≤ β * h := by nlinarith
  have h1 := (abs_le.mp hhor).1
  have h2 := (abs_le.mp hscale).1
  rw [hbabs] at h1 h2
  linarith

theorem large_scale_positive {β h horizontal scale V : ℝ}
    (hV : 1 ≤ V) (hh : -V ≤ h) (hh' : h ≤ -1)
    (hhor : |horizontal| ≤ |β| / 4) (hscale : 4 * |β| * V ≤ scale)
    (hβ : β ≠ 0) : 0 < horizontal + β * h + scale := by
  have hb : 0 < |β| := abs_pos.mpr hβ
  have hhabs : |h| ≤ V := by rw [abs_le]; constructor <;> linarith
  have hmul : |β * h| ≤ |β| * V := by rw [abs_mul]; gcongr
  have h1 := (abs_le.mp hhor).1
  have h2 := (abs_le.mp hmul).1
  nlinarith

theorem large_horizontal_sign {β h horizontal V : ℝ}
    (hV : 0 ≤ V) (hh : |h| ≤ V) (hlarge : 2 * |β| * V < |horizontal|) :
    (0 < horizontal + β * h ↔ 0 < horizontal) := by
  have hmul : |β * h| ≤ |β| * V := by rw [abs_mul]; gcongr
  have hb : 0 ≤ |β| * V := mul_nonneg (abs_nonneg _) hV
  rcases le_or_gt 0 horizontal with hpos | hneg
  · rw [abs_of_nonneg hpos] at hlarge
    have hmin := (abs_le.mp hmul).1
    constructor <;> intro h <;> linarith
  · rw [abs_of_neg hneg] at hlarge
    have hmax := (abs_le.mp hmul).2
    constructor <;> intro h <;> linarith

end Erdos269Proof

end

/- Inlined local module SourcePolarityChamber. -/
section



/-! A common choice of two pure radii and one integer amplifier. -/

open scoped BigOperators

namespace Erdos269Proof

private theorem chamber_rung_ratio {q C : ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C)
    {i j : ℕ} (hij : i < j) : q * (C * q ^ i) ≤ C * q ^ j := by
  rw [show q * (C * q ^ i) = C * q ^ (i + 1) by rw [pow_succ]; ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (Nat.succ_le_of_lt hij)) hC

theorem sourceChamber_radius_choice {J : Type*} (guards : Finset J) (β slope : J → ℝ)
    {radius V K : ℝ} (hradius : 0 < radius) (hV : 1 ≤ V) (hK : 1 ≤ K) :
    let q := 2048 * V * K
    ∃ r : ℝ, radius / q ^ guards.card ≤ r ∧ r ≤ radius ∧
      ∀ j ∈ guards, β j ≠ 0 →
        |slope j| * r ≤ |β j| / 32 ∨ 64 * |β j| * V * K ≤ |slope j| * r := by
  classical
  dsimp only
  let q := 2048 * V * K
  have hq : 1 ≤ q := by dsimp [q]; nlinarith
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  let F := guards.card
  let candidates := (Finset.univ : Finset (Fin (F + 1)))
  let active := guards.filter (fun j => β j ≠ 0 ∧ slope j ≠ 0)
  let level (i : Fin (F + 1)) := (radius / q ^ F) * q ^ i.val
  have hscale (j : J) (hj : j ∈ active) : 0 < |slope j| :=
    abs_pos.mpr (Finset.mem_filter.mp hj).2.2
  have hβ (j : J) (hj : j ∈ active) : 0 < |β j| :=
    abs_pos.mpr (Finset.mem_filter.mp hj).2.1
  have hsize : active.card < candidates.card := by
    have hle : active.card ≤ guards.card := Finset.card_le_card (Finset.filter_subset _ _)
    simp only [candidates, Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le hle
  have hratio (j : J) (hj : j ∈ active) :
      (64 * |β j| * V * K) / (|β j| / 32) = q := by
    field_simp [(hβ j hj).ne']
    dsimp [q]
    ring
  obtain ⟨i, _, hi⟩ := simultaneous_geometric_choice active candidates level
    (fun j => |β j| / 32) (fun j => 64 * |β j| * V * K) (fun j => |slope j|)
    (fun j hj => div_pos (hβ j hj) (by norm_num)) hscale
    (fun j hj a b hab => by
      rw [hratio j hj]
      exact chamber_rung_ratio hq (div_nonneg hradius.le (pow_nonneg hqpos.le _)) hab) hsize
  refine ⟨level i, ?_, ?_, ?_⟩
  · change radius / q ^ F ≤ radius / q ^ F * q ^ i.val
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq)
  · change (radius / q ^ F) * q ^ i.val ≤ radius
    have hiF : i.val ≤ F := Nat.le_of_lt_succ i.isLt
    calc
      _ ≤ (radius / q ^ F) * q ^ F :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hiF) (by positivity)
      _ = radius := div_mul_cancel₀ radius (pow_ne_zero _ hqpos.ne')
  · intro j hj hb
    by_cases hz : slope j = 0
    · left
      simpa [hz] using (show 0 ≤ |β j| / 32 by positivity)
    · exact hi j (Finset.mem_filter.mpr ⟨hj, hb, hz⟩)

theorem sourceChamber_amplifier_choice {J : Type*} (guards : Finset J) (β θ : J → ℝ)
    {V M : ℝ} (hV : 1 ≤ V) (hM : 1 ≤ M)
    (base : ℕ) (hbase : 128 * M * V ≤ (base : ℝ)) :
    ∃ A : ℕ, 1 ≤ A ∧ A ≤ base ^ guards.card ∧
      ∀ j ∈ guards, β j ≠ 0 →
        (A : ℝ) * |θ j| ≤ |β j| / (8 * M) ∨ 4 * |β j| * V ≤ (A : ℝ) * |θ j| := by
  classical
  let F := guards.card
  let candidates := (Finset.univ : Finset (Fin (F + 1)))
  let active := guards.filter (fun j => β j ≠ 0 ∧ θ j ≠ 0)
  let level (i : Fin (F + 1)) := (base : ℝ) ^ i.val
  have hbase_one : 1 ≤ (base : ℝ) := by nlinarith
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hβ (j : J) (hj : j ∈ active) : 0 < |β j| :=
    abs_pos.mpr (Finset.mem_filter.mp hj).2.1
  have hsize : active.card < candidates.card := by
    have hle : active.card ≤ guards.card := Finset.card_le_card (Finset.filter_subset _ _)
    simp only [candidates, Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le hle
  have hratio (j : J) (hj : j ∈ active) :
      (4 * |β j| * V) / (|β j| / (8 * M)) ≤ (base : ℝ) := by
    have heq : (4 * |β j| * V) / (|β j| / (8 * M)) = 32 * M * V := by
      field_simp [(hβ j hj).ne', hMpos.ne'] <;> norm_num
    rw [heq]
    nlinarith
  obtain ⟨i, _, hi⟩ := simultaneous_geometric_choice active candidates level
    (fun j => |β j| / (8 * M)) (fun j => 4 * |β j| * V) (fun j => |θ j|)
    (fun j hj => div_pos (hβ j hj) (by positivity))
    (fun _ hj => abs_pos.mpr (Finset.mem_filter.mp hj).2.2)
    (fun j hj a b hab => by
      calc
        _ ≤ (base : ℝ) * level a := mul_le_mul_of_nonneg_right (hratio j hj) (by dsimp [level]; positivity)
        _ ≤ level b := by
          simpa [level] using (chamber_rung_ratio hbase_one
            (show (0 : ℝ) ≤ 1 by norm_num) hab)) hsize
  have hn : 1 ≤ base := by exact_mod_cast hbase_one
  refine ⟨base ^ i.val, one_le_pow₀ hn, pow_le_pow_right₀ hn (Nat.le_of_lt_succ i.isLt), ?_⟩
  intro j hj hb
  by_cases hz : θ j = 0
  · left
    simpa [hz] using (show 0 ≤ |β j| / (8 * M) by positivity)
  · simpa only [Nat.cast_pow, level, mul_comm ((base : ℝ) ^ i.val)] using
      hi j (Finset.mem_filter.mpr ⟨hj, hb, hz⟩)

theorem sourceChamber_common_choices {J : Type*} (guards : Finset J)
    (β θ timeSlope phaseSlope : J → ℝ)
    {time phase V M K : ℝ} (htime : 0 < time) (hphase : 0 < phase)
    (hV : 1 ≤ V) (hM : 1 ≤ M) (hK : 1 ≤ K)
    (base : ℕ) (hbase : 128 * M * V ≤ (base : ℝ)) :
    let q := 2048 * V * K
    ∃ (T W : ℝ) (A : ℕ),
      (time / q ^ guards.card ≤ T ∧ T ≤ time) ∧
      (phase / q ^ guards.card ≤ W ∧ W ≤ phase) ∧
      (1 ≤ A ∧ A ≤ base ^ guards.card) ∧
      ∀ j ∈ guards, β j ≠ 0 →
        (|timeSlope j| * T ≤ |β j| / 32 ∨ 64 * |β j| * V * K ≤ |timeSlope j| * T) ∧
        (|phaseSlope j| * W ≤ |β j| / 32 ∨ 64 * |β j| * V * K ≤ |phaseSlope j| * W) ∧
        ((A : ℝ) * |θ j| ≤ |β j| / (8 * M) ∨ 4 * |β j| * V ≤ (A : ℝ) * |θ j|) := by
  obtain ⟨T, hT1, hT2, hT⟩ := sourceChamber_radius_choice guards β timeSlope htime hV hK
  obtain ⟨W, hW1, hW2, hW⟩ := sourceChamber_radius_choice guards β phaseSlope hphase hV hK
  obtain ⟨A, hA1, hA2, hA⟩ := sourceChamber_amplifier_choice guards β θ hV hM base hbase
  exact ⟨T, W, A, ⟨hT1, hT2⟩, ⟨hW1, hW2⟩, ⟨hA1, hA2⟩,
    fun j hj hb => ⟨hT j hj hb, hW j hj hb, hA j hj hb⟩⟩

end Erdos269Proof

end

/- Inlined local module SourcePolarityChamberSigns. -/
section


/-! Exact signs at actual negative offsets after the selected slab deletions. -/

open scoped BigOperators

namespace Erdos269Proof

def sourceChamberAgrees (current reference : ℝ) : Prop :=
  (current = 0 ↔ reference = 0) ∧ (0 < current ↔ 0 < reference)

private theorem chamber_agrees_of_neg {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    sourceChamberAgrees a b := by
  simp [sourceChamberAgrees, ha.ne, hb.ne, not_lt_of_ge ha.le, not_lt_of_ge hb.le]

private theorem chamber_agrees_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    sourceChamberAgrees a b := by simp [sourceChamberAgrees, ha.ne', hb.ne', ha, hb]

theorem sourceChamber_large_horizontal {β horizontal scale h V : ℝ}
    (hV : 1 ≤ V) (hlower : -V ≤ h) (hupper : h ≤ -1)
    (hlarge : 2 * |β| * V < |horizontal + scale|) :
    sourceChamberAgrees (horizontal + β * h + scale) (horizontal + β * (-1) + scale) := by
  have hbounded (u : ℝ) (hlo : -V ≤ u) (hhi : u ≤ -1) : |u| ≤ V :=
    abs_le.mpr ⟨hlo, hhi.trans (by linarith)⟩
  have hV0 : 0 ≤ V := by linarith
  have hVmul : 0 ≤ |β| * V := mul_nonneg (abs_nonneg _) hV0
  have hne (u : ℝ) (hu : |u| ≤ V) : horizontal + β * u + scale ≠ 0 := by
    intro hz
    have hrep : horizontal + scale = -(β * u) := by linarith
    have habs : |β * u| ≤ |β| * V := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
    rw [hrep, abs_neg] at hlarge
    linarith
  have hu := hbounded h hlower hupper
  have href : |(-1 : ℝ)| ≤ V := by simpa using hV
  refine ⟨by simp only [hne h hu, hne (-1) href], ?_⟩
  have h1 := large_horizontal_sign hV0 hu hlarge
  have h2 := large_horizontal_sign hV0 href hlarge
  simpa only [add_right_comm horizontal] using h1.trans h2.symm

theorem sourceChamber_small_scale {β horizontal scale h : ℝ} (hb : β ≠ 0) (hh : h ≤ -1)
    (hhor : |horizontal| ≤ |β| / 4) (hscale : |scale| ≤ |β| / 4) :
    sourceChamberAgrees (horizontal + β * h + scale) (horizontal + β * (-1) + scale) := by
  obtain hβ | hβ := lt_or_gt_of_ne hb
  · exact chamber_agrees_of_pos (weak_scale_positive hβ hh hhor hscale)
      (weak_scale_positive hβ le_rfl hhor hscale)
  · rw [abs_of_pos hβ] at hhor hscale
    exact chamber_agrees_of_neg (weak_scale_negative hβ hh hhor hscale)
      (weak_scale_negative hβ le_rfl hhor hscale)

theorem sourceChamber_large_scale {β horizontal scale h V : ℝ} (hb : β ≠ 0)
    (hV : 1 ≤ V) (hlower : -V ≤ h) (hupper : h ≤ -1)
    (hhor : |horizontal| ≤ |β| / 4) (hscale : 4 * |β| * V ≤ |scale|) :
    sourceChamberAgrees (horizontal + β * h + scale) (horizontal + β * (-1) + scale) := by
  have href : -V ≤ (-1 : ℝ) := by linarith
  by_cases hpos : 0 ≤ scale
  · rw [abs_of_nonneg hpos] at hscale
    exact chamber_agrees_of_pos (large_scale_positive hV hlower hupper hhor hscale hb)
      (large_scale_positive hV href le_rfl hhor hscale hb)
  · rw [abs_of_neg (lt_of_not_ge hpos)] at hscale
    have hnegHor : |-horizontal| ≤ |-β| / 4 := by simpa only [abs_neg] using hhor
    have hnegScale : 4 * |-β| * V ≤ -scale := by simpa only [abs_neg] using hscale
    have hnegβ : -β ≠ 0 := neg_ne_zero.mpr hb
    apply chamber_agrees_of_neg
    · linarith only [large_scale_positive hV hlower hupper hnegHor hnegScale hnegβ]
    · linarith only [large_scale_positive hV href le_rfl hnegHor hnegScale hnegβ]

theorem sourceChamber_agrees_at_label {β θ A m M V h horizontal timeAmp phaseAmp : ℝ}
    (hV : 1 ≤ V) (hM : 1 ≤ M) (hA : 1 ≤ A) (hm : 1 ≤ m) (hmM : m ≤ M)
    (hlower : -V ≤ h) (hupper : h ≤ -1) (hhor : |horizontal| ≤ timeAmp + phaseAmp)
    (hamplifier : β ≠ 0 → A * |θ| ≤ |β| / (8 * M) ∨ 4 * |β| * V ≤ A * |θ|)
    (hsurvives : β ≠ 0 → (timeAmp ≤ |β| / 32 ∧ phaseAmp ≤ |β| / 32) ∨
      2 * |β| * V < |horizontal + θ * (A * m)|) :
    sourceChamberAgrees (horizontal + β * h + θ * (A * m))
      (horizontal + β * (-1) + θ * (A * m)) := by
  by_cases hb : β = 0
  · simp [sourceChamberAgrees, hb]
  obtain ⟨htime, hphase⟩ | hslab := hsurvives hb
  · have hhor' : |horizontal| ≤ |β| / 4 := by linarith [abs_nonneg β]
    have hscale : |θ * (A * m)| = m * (A * |θ|) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ A * m)]
      ring
    obtain hsmall | hlarge := hamplifier hb
    · apply sourceChamber_small_scale hb hupper hhor'
      rw [hscale]
      have hMpos : 0 < M := zero_lt_one.trans_le hM
      have hbound : (|β| / (8 * M)) * M = |β| / 8 := by field_simp [hMpos.ne']
      calc
        _ ≤ M * (A * |θ|) := mul_le_mul_of_nonneg_right hmM (by positivity)
        _ ≤ M * (|β| / (8 * M)) := mul_le_mul_of_nonneg_left hsmall hMpos.le
        _ ≤ |β| / 4 := by linarith [abs_nonneg β]
    · apply sourceChamber_large_scale hb hV hlower hupper hhor'
      rw [hscale]
      exact hlarge.trans (le_mul_of_one_le_left (by positivity) hm)
  · exact sourceChamber_large_horizontal hV hlower hupper hslab

theorem sourceChamber_slab_relative_width {β V K amplitude : ℝ}
    (hβ : β ≠ 0) (hV : 1 ≤ V) (hK : 1 ≤ K)
    (hlarge : 64 * |β| * V * K ≤ amplitude) :
    0 < amplitude ∧ 2 * |β| * V / amplitude ≤ 1 / (32 * K) := by
  have hb : 0 < |β| := abs_pos.mpr hβ
  have ha : 0 < amplitude := (show 0 < 64 * |β| * V * K by positivity).trans_le hlarge
  refine ⟨ha, ?_⟩
  apply (div_le_div_iff₀ ha (show 0 < 32 * K by positivity)).mpr
  linarith only [hlarge]

theorem sourceChamber_actual_left_offset {K : Type*} (slots : Finset K)
    (scale own : K → ℤ) (u : ℤ) {U M H : ℝ} (hu : -U ≤ (u : ℝ)) (hleft : u ≤ -1)
    (hscale : ∀ i ∈ slots, 0 ≤ scale i ∧ (scale i : ℝ) ≤ M)
    (hown : ∀ i ∈ slots, own i ≤ 0) (hH : (∑ i ∈ slots, -(own i : ℝ)) ≤ H)
    (hM : 0 ≤ M) :
    -(U + M * H) ≤ ((u + ∑ i ∈ slots, scale i * own i : ℤ) : ℝ) ∧
      ((u + ∑ i ∈ slots, scale i * own i : ℤ) : ℝ) ≤ -1 := by
  push_cast
  have hneg : (∑ i ∈ slots, (scale i : ℝ) * own i) ≤ 0 :=
    Finset.sum_nonpos (fun i hi => mul_nonpos_of_nonneg_of_nonpos
      (by exact_mod_cast (hscale i hi).1) (by exact_mod_cast hown i hi))
  have hbound : (∑ i ∈ slots, (scale i : ℝ) * own i) ≥ -M * H := by
    calc
      -M * H ≤ -M * (∑ i ∈ slots, -(own i : ℝ)) :=
        mul_le_mul_of_nonpos_left hH (neg_nonpos.mpr hM)
      _ ≤ ∑ i ∈ slots, (scale i : ℝ) * own i := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        have ho : (own i : ℝ) ≤ 0 := by exact_mod_cast hown i hi
        simpa only [neg_mul_neg] using mul_le_mul_of_nonpos_right (hscale i hi).2 ho
  have hleft' : (u : ℝ) ≤ -1 := by exact_mod_cast hleft
  exact ⟨by linarith, by linarith⟩

end Erdos269Proof

end

/- Inlined local module SourcePolarity. -/
section





/-! The polarized vertex sum expanded by its common tight-row subsets. -/

open scoped BigOperators

namespace Erdos269Proof

noncomputable def polarizedRow (positive inside : Prop) : ℤ := by
  classical
  exact if positive then predicateBit inside else predicateBit inside - 1

noncomputable def polarizedBasis {R : Type*} (I : Finset R)
    (positive inside : R → Prop) : ℤ :=
  ∏ i ∈ I, polarizedRow (positive i) (inside i)

noncomputable def polarizedSum {R : Type*} (vertices : Finset (Finset R))
    (positive : Finset R → R → Prop) (inside : R → Prop) : ℤ :=
  ∑ I ∈ vertices, polarizedBasis I (positive I) inside

theorem polarizedRow_expand (positive inside : Prop) :
    polarizedRow positive inside = predicateBit positive + (predicateBit inside - 1) := by
  classical
  by_cases h : positive <;> simp [polarizedRow, predicateBit, h]

theorem product_predicateBit {R : Type*} (s : Finset R) (P : R → Prop) :
    (∏ i ∈ s, predicateBit (P i)) = predicateBit (∀ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [predicateBit]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ih]
    by_cases h : P i <;> by_cases hs : ∀ j ∈ s, P j <;>
      simp [predicateBit, h, hs]

theorem polarizedBasis_expand {R : Type*} [DecidableEq R]
    (I : Finset R) (positive inside : R → Prop) :
    polarizedBasis I positive inside =
      ∑ J ∈ I.powerset, (∏ i ∈ J, (predicateBit (inside i) - 1)) *
        predicateBit (∀ i ∈ I \ J, positive i) := by
  simp only [polarizedBasis, polarizedRow_expand, add_comm (predicateBit (positive _))]
  rw [Finset.prod_add]
  simp only [product_predicateBit]

noncomputable def minimizingBases {R : Type*} [DecidableEq R]
    (vertices : Finset (Finset R)) (positive : Finset R → R → Prop) (J : Finset R) :
    Finset (Finset R) := by
  classical
  exact vertices.filter (fun I => J ⊆ I ∧ ∀ i ∈ I \ J, positive I i)

theorem polarizedSum_expand {R : Type*} [Fintype R] [DecidableEq R]
    (vertices : Finset (Finset R)) (positive : Finset R → R → Prop) (inside : R → Prop) :
    polarizedSum vertices positive inside =
      ∑ J ∈ (Finset.univ : Finset R).powerset,
        (∏ i ∈ J, (predicateBit (inside i) - 1)) *
          ((minimizingBases vertices positive J).card : ℤ) := by
  classical
  unfold polarizedSum
  calc
    _ = ∑ I ∈ vertices, ∑ J ∈ (Finset.univ : Finset R).powerset,
        (∏ i ∈ J, (predicateBit (inside i) - 1)) *
          predicateBit (J ⊆ I ∧ ∀ i ∈ I \ J, positive I i) := by
      apply Finset.sum_congr rfl
      intro I hI
      rw [polarizedBasis_expand]
      refine Finset.sum_subset_zero_on_sdiff (Finset.powerset_mono.mpr (Finset.subset_univ I)) ?_ ?_
      · intro J hJ
        have hnot := (Finset.mem_sdiff.mp hJ).2
        have h : ¬ (J ⊆ I ∧ ∀ i ∈ I \ J, positive I i) :=
          fun h => hnot (Finset.mem_powerset.mpr h.1)
        rw [predicateBit, if_neg h, mul_zero]
      · intro J hJ
        simp [Finset.mem_powerset.mp hJ]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro J hJ
      rw [← Finset.mul_sum]
      congr 1
      simp [minimizingBases, predicateBit]

theorem polarizedSum_objective_independent {R : Type*} [Fintype R] [DecidableEq R]
    (vertices : Finset (Finset R)) (positive first : Finset R → R → Prop)
    (inside : R → Prop)
    (hcount : ∀ J, (minimizingBases vertices positive J).card =
      (minimizingBases vertices first J).card) :
    polarizedSum vertices positive inside = polarizedSum vertices first inside := by
  simp only [polarizedSum_expand, hcount]

end Erdos269Proof

end
