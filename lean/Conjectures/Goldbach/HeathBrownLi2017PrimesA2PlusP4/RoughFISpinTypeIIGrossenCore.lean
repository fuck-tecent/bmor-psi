import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.GaussianGrossenPrimeSW

/-!
# Full-Frequency Hecke Grossencharacter Core (`gAngleCharM`, 3-4-1, 2D Character Sum)

Provides full-frequency angular characters `gAngleCharM m` (`m : ℤ`), unit compatibility
`IsCompatChar m χ`, the exponential L-series identity, the 3-4-1 inequality, and the uniform
2D character sum bound `norm_gGrossenDirSumM_le` for `¬ 4 ∣ m`.
-/

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter Topology

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

noncomputable section

section AllFreqGrossenCore

open GaussianChen

def gAngleCharM (m : ℤ) (z : GaussianInt) : ℂ :=
  if z = 0 then 0 else (angleUnit (gToC z)) ^ m

lemma gAngleCharM_zero_arg (m : ℤ) : gAngleCharM m 0 = 0 := by simp [gAngleCharM]

lemma gAngleCharM_one (m : ℤ) : gAngleCharM m 1 = 1 := by
  unfold gAngleCharM angleUnit; simp [gToC_one]

lemma gAngleCharM_zero_freq {z : GaussianInt} (hz : z ≠ 0) : gAngleCharM 0 z = 1 := by
  simp [gAngleCharM, hz]

lemma gAngleCharM_four_mul (k : ℤ) (z : GaussianInt) :
    gAngleCharM (4 * k) z = gAngleChar k z := rfl

lemma gAngleCharM_mul (m : ℤ) (x y : GaussianInt) :
    gAngleCharM m (x * y) = gAngleCharM m x * gAngleCharM m y := by
  by_cases hx : x = 0
  · simp [gAngleCharM, hx]
  by_cases hy : y = 0
  · simp [gAngleCharM, hy]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  unfold gAngleCharM
  rw [ite_eq_right hxy, ite_eq_right hx, ite_eq_right hy, gToC_mul, angleUnit_mul, mul_zpow]

lemma norm_gAngleCharM_le_one (m : ℤ) (z : GaussianInt) : ‖gAngleCharM m z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [gAngleCharM, hz]
  · unfold gAngleCharM
    rw [ite_eq_right hz, norm_zpow, norm_angleUnit_of_ne_zero ((gToC_ne_zero_iff z).2 hz), one_zpow]

lemma gAngleCharM_sq (m : ℤ) (z : GaussianInt) :
    gAngleCharM m z ^ 2 = gAngleCharM (2 * m) z := by
  by_cases hz : z = 0
  · simp [gAngleCharM, hz]
  · unfold gAngleCharM
    rw [ite_eq_right hz, ite_eq_right hz, ← zpow_natCast, ← zpow_mul]
    congr 1; push_cast; ring

lemma gAngleCharM_gi (m : ℤ) : gAngleCharM m gi = Complex.I ^ m := by
  unfold gAngleCharM angleUnit
  have hne : gi ≠ 0 := by intro h; have := congrArg Zsqrtd.im h; simp [gi] at this
  rw [ite_eq_right hne, gToC_gi, ite_eq_right Complex.I_ne_zero, Complex.norm_I, Complex.ofReal_one, div_one]

lemma angleCharM_lipschitz (m : ℤ) {w₁ w₂ : ℂ} (h1 : w₁ ≠ 0) (h2 : w₂ ≠ 0) :
    ‖(angleUnit w₁) ^ m - (angleUnit w₂) ^ m‖ ≤ 2 * (m.natAbs : ℝ) * ‖w₁ - w₂‖ / ‖w₁‖ := by
  have hu1 : ‖angleUnit w₁‖ = 1 := norm_angleUnit_of_ne_zero h1
  have hu2 : ‖angleUnit w₂‖ = 1 := norm_angleUnit_of_ne_zero h2
  have hlip := zpow_unit_lipschitz hu1 hu2 m
  have ha := angleUnit_lipschitz h1 h2
  calc ‖(angleUnit w₁) ^ m - (angleUnit w₂) ^ m‖
      ≤ (m.natAbs : ℝ) * ‖angleUnit w₁ - angleUnit w₂‖ := hlip
    _ ≤ (m.natAbs : ℝ) * (2 * ‖w₁ - w₂‖ / ‖w₁‖) :=
        mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)
    _ = 2 * (m.natAbs : ℝ) * ‖w₁ - w₂‖ / ‖w₁‖ := by ring

/-- Compatibility condition ensuring `z ↦ χ(z) * (z / ‖z‖)^m` is invariant under `gUnits`. -/
def IsCompatChar {d : GaussianInt} (m : ℤ) (χ : GaussianChar d) : Prop :=
  gCharEval χ gi * Complex.I ^ m = 1

lemma isCompatChar_unit {d : GaussianInt} {m : ℤ} {χ : GaussianChar d}
    (hc : IsCompatChar m χ) {u : GaussianInt} (hu : IsUnit u) :
    gCharEval χ u * gAngleCharM m u = 1 := by
  have hmem : u ∈ gUnits := (mem_gUnits_iff u).2 hu
  have hgi : gCharEval χ gi * gAngleCharM m gi = 1 := by rwa [gAngleCharM_gi]
  simp only [gUnits, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · rw [gCharEval_one, gAngleCharM_one, mul_one]
  · have hneg1 : (-1 : GaussianInt) = gi * gi := by apply Zsqrtd.ext <;> simp [gi]
    rw [hneg1, gCharEval_mul, gAngleCharM_mul]
    calc (gCharEval χ gi * gCharEval χ gi) * (gAngleCharM m gi * gAngleCharM m gi)
        = (gCharEval χ gi * gAngleCharM m gi) * (gCharEval χ gi * gAngleCharM m gi) := by ring
      _ = 1 := by rw [hgi, mul_one]
  · exact hgi
  · have hnegi : (-gi : GaussianInt) = gi * (gi * gi) := by apply Zsqrtd.ext <;> simp [gi]
    rw [hnegi, gCharEval_mul, gCharEval_mul, gAngleCharM_mul, gAngleCharM_mul]
    calc (gCharEval χ gi * (gCharEval χ gi * gCharEval χ gi)) *
          (gAngleCharM m gi * (gAngleCharM m gi * gAngleCharM m gi))
        = (gCharEval χ gi * gAngleCharM m gi) ^ 3 := by ring
      _ = 1 := by rw [hgi, one_pow]

lemma isCompatChar_primary {d : GaussianInt} {m : ℤ} {χ : GaussianChar d}
    (hc : IsCompatChar m χ) (z : GaussianInt) :
    gCharEval χ (primary z) * gAngleCharM m (primary z) = gCharEval χ z * gAngleCharM m z := by
  rw [primary, gCharEval_mul, gAngleCharM_mul]
  calc (gCharEval χ (primaryUnit z) * gCharEval χ z) *
        (gAngleCharM m (primaryUnit z) * gAngleCharM m z)
      = (gCharEval χ (primaryUnit z) * gAngleCharM m (primaryUnit z)) *
        (gCharEval χ z * gAngleCharM m z) := by ring
    _ = gCharEval χ z * gAngleCharM m z := by
        rw [isCompatChar_unit hc (primaryUnit_isUnit z), one_mul]

lemma isCompatChar_sq {d : GaussianInt} {m : ℤ} {χ : GaussianChar d}
    (hc : IsCompatChar m χ) : IsCompatChar (2 * m) (χ ^ 2) := by
  unfold IsCompatChar at hc ⊢
  have hmul : gCharEval (χ ^ 2) gi = gCharEval χ gi * gCharEval χ gi := by
    unfold gCharEval; rw [sq, MulChar.mul_apply]
  rw [hmul, show (2 : ℤ) * m = m + m by ring, zpow_add₀ Complex.I_ne_zero]
  calc (gCharEval χ gi * gCharEval χ gi) * (Complex.I ^ m * Complex.I ^ m)
      = (gCharEval χ gi * Complex.I ^ m) ^ 2 := by ring
    _ = 1 := by rw [hc, one_pow]

lemma isCompatChar_ne_one_of_not_four_dvd {d : GaussianInt} {m : ℤ} {χ : GaussianChar d}
    (hm : ¬ (4 : ℤ) ∣ m) (hc : IsCompatChar m χ) : χ ≠ 1 := by
  intro h1
  subst h1
  unfold IsCompatChar at hc
  have hgi_cop : IsCoprime gi d := ⟨-gi, 0, by apply Zsqrtd.ext <;> simp [gi]⟩
  have h1gi : gCharEval (1 : GaussianChar d) gi = 1 := by
    unfold gCharEval; exact MulChar.one_apply (isUnit_gModMk_iff.2 hgi_cop)
  rw [h1gi, one_mul] at hc
  have hmod : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  have hpow4 : Complex.I ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast]; norm_num
  have hdecomp : Complex.I ^ m = Complex.I ^ (m % 4) := by
    have hm_eq : m = 4 * (m / 4) + m % 4 := by omega
    conv_lhs => rw [hm_eq, zpow_add₀ Complex.I_ne_zero, zpow_mul, hpow4, one_zpow, one_mul]
  rw [hdecomp] at hc
  rcases hmod with h | h | h
  · rw [h, zpow_one] at hc
    have := congrArg Complex.im hc; simp at this
  · rw [h, show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast, Complex.I_sq] at hc
    norm_num at hc
  · rw [h, show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast] at hc
    have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    rw [h3] at hc
    have := congrArg Complex.im hc; simp at this

lemma isEvenChar_sq_of_two_dvd {d : GaussianInt} {m : ℤ} {χ : GaussianChar d}
    (h2 : (2 : ℤ) ∣ m) (hc : IsCompatChar m χ) : IsEvenChar (χ ^ 2) := by
  have hc2 := isCompatChar_sq hc
  rcases h2 with ⟨k, rfl⟩
  have h4 : Complex.I ^ (2 * (2 * k)) = 1 := by
    rw [show 2 * (2 * k) = 4 * k by ring, zpow_mul,
      show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast]
    norm_num
  unfold IsCompatChar at hc2
  rw [h4, mul_one] at hc2
  unfold IsEvenChar
  exact hc2

lemma sum_gUnits_compat {d : GaussianInt} (m : ℤ) (χ : GaussianChar d) :
    ∑ u ∈ gUnits, gCharEval χ u * gAngleCharM m u =
      if IsCompatChar m χ then (4 : ℂ) else 0 := by
  set α : ℂ := gCharEval χ gi * Complex.I ^ m
  have hgi : gCharEval χ gi * gAngleCharM m gi = α := by rw [gAngleCharM_gi]
  have hneg1 : (-1 : GaussianInt) = gi * gi := by apply Zsqrtd.ext <;> simp [gi]
  have hnegi : (-gi : GaussianInt) = gi * (gi * gi) := by apply Zsqrtd.ext <;> simp [gi]
  have hα4 : α ^ 4 = 1 := by
    have hgi4 : gi * gi * gi * gi = (1 : GaussianInt) := by apply Zsqrtd.ext <;> simp [gi]
    have hch4 : gCharEval χ gi ^ 4 = 1 := by
      calc gCharEval χ gi ^ 4 = gCharEval χ (gi * gi * gi * gi) := by
            rw [gCharEval_mul, gCharEval_mul, gCharEval_mul]; ring
        _ = gCharEval χ 1 := by rw [hgi4]
        _ = 1 := gCharEval_one χ
    have hI4 : (Complex.I ^ m) ^ 4 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
        show ((4 : ℕ) : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast]
      norm_num
    calc α ^ 4 = gCharEval χ gi ^ 4 * (Complex.I ^ m) ^ 4 := by dsimp [α]; ring
      _ = 1 := by rw [hch4, hI4, mul_one]
  have hsum : ∑ u ∈ gUnits, gCharEval χ u * gAngleCharM m u = 1 + α ^ 2 + α + α ^ 3 := by
    have h1 : (1 : GaussianInt) ∉ ({-1, gi, -gi} : Finset GaussianInt) := by decide
    have h2 : (-1 : GaussianInt) ∉ ({gi, -gi} : Finset GaussianInt) := by decide
    have h3 : (gi : GaussianInt) ∉ ({-gi} : Finset GaussianInt) := by decide
    change ∑ u ∈ ({1, -1, gi, -gi} : Finset GaussianInt), gCharEval χ u * gAngleCharM m u = _
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    have t1 : gCharEval χ 1 * gAngleCharM m 1 = 1 := by rw [gCharEval_one, gAngleCharM_one, mul_one]
    have t2 : gCharEval χ (-1) * gAngleCharM m (-1) = α ^ 2 := by
      rw [hneg1, gCharEval_mul, gAngleCharM_mul, ← hgi]; ring
    have t4 : gCharEval χ (-gi) * gAngleCharM m (-gi) = α ^ 3 := by
      rw [hnegi, gCharEval_mul, gCharEval_mul, gAngleCharM_mul, gAngleCharM_mul, ← hgi]; ring
    rw [t1, t2, hgi, t4]; ring
  rw [hsum]
  by_cases hc : IsCompatChar m χ
  · have hα1 : α = 1 := hc
    rw [ite_eq_left hc, hα1]; norm_num
  · have hα_ne : α ≠ 1 := hc
    rw [ite_eq_right hc]
    have hfac : (α - 1) * (1 + α ^ 2 + α + α ^ 3) = α ^ 4 - 1 := by ring
    rw [hα4, sub_self] at hfac
    exact (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 hα_ne)

/-- Full-frequency Grossencharacter Dirichlet coefficient. -/
def gGrossenDirCoeffM {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) (n : ℕ) : ℂ :=
  ∑ z ∈ gPrimaryNormSet n, gCharEval χ z * gAngleCharM m z

/-- Full-frequency Grossencharacter truncated sum. -/
def gGrossenDirSumM {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) (N : ℕ) : ℂ :=
  ∑ z ∈ gPrimaryBall N, gCharEval χ z * gAngleCharM m z

/-- Full-frequency prime-power Grossencharacter Dirichlet coefficient. -/
def gGrossenPrimeCoeffM {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) (n : ℕ) : ℂ :=
  ∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval χ z * gAngleCharM m z

/-- Full-frequency log-series Grossencharacter Dirichlet coefficient. -/
def gGrossenLogCoeffM {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) (n : ℕ) : ℂ :=
  if n ≤ 1 then 0 else gGrossenPrimeCoeffM χ m n / (Real.log (n : ℝ) : ℂ)

lemma gGrossenDirCoeffM_zero {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) :
    gGrossenDirCoeffM χ m 0 = 0 := by simp [gGrossenDirCoeffM, gPrimaryNormSet_zero]

lemma gGrossenDirCoeffM_one {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) :
    gGrossenDirCoeffM χ m 1 = 1 := by
  simp [gGrossenDirCoeffM, gPrimaryNormSet_one, gCharEval_one, gAngleCharM_one]

lemma gGrossenPrimeCoeffM_zero {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) :
    gGrossenPrimeCoeffM χ m 0 = 0 := by simp [gGrossenPrimeCoeffM, gPrimaryNormSet_zero]

lemma gGrossenPrimeCoeffM_one {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) :
    gGrossenPrimeCoeffM χ m 1 = 0 := by
  simp [gGrossenPrimeCoeffM, gPrimaryNormSet_one, gLambda_one]

lemma gGrossenDirSumM_eq_sum_coeff {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) (N : ℕ) :
    gGrossenDirSumM χ m N = ∑ n ∈ Finset.Icc 1 N, gGrossenDirCoeffM χ m n :=
  sum_gPrimaryBall_eq_sum_norm N (fun z => gCharEval χ z * gAngleCharM m z)

lemma norm_gGrossenDirCoeffM_le {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (m : ℤ) (n : ℕ) :
    ‖gGrossenDirCoeffM χ m n‖ ≤ (gRepCount n : ℝ) := by
  unfold gGrossenDirCoeffM gRepCount
  calc ‖∑ z ∈ gPrimaryNormSet n, gCharEval χ z * gAngleCharM m z‖
      ≤ ∑ z ∈ gPrimaryNormSet n, ‖gCharEval χ z * gAngleCharM m z‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ gPrimaryNormSet n, (1 : ℝ) := Finset.sum_le_sum fun z _ => by
          rw [norm_mul]
          exact (mul_le_mul (norm_gCharEval_le_one hd χ z) (norm_gAngleCharM_le_one m z)
            (norm_nonneg _) zero_le_one).trans (by norm_num)
    _ = ((gPrimaryNormSet n).card : ℝ) := by simp

lemma norm_gGrossenPrimeCoeffM_le {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (m : ℤ) (n : ℕ) :
    ‖gGrossenPrimeCoeffM χ m n‖ ≤ 2 * Real.log (n : ℝ) := by
  by_cases hn1 : n ≤ 1
  · have h0 : gGrossenPrimeCoeffM χ m n = 0 := by
      interval_cases n
      · exact gGrossenPrimeCoeffM_zero χ m
      · exact gGrossenPrimeCoeffM_one χ m
    rw [h0, norm_zero]
    have hlog : 0 ≤ Real.log (n : ℝ) := by interval_cases n <;> simp
    linarith only [hlog]
  unfold gGrossenPrimeCoeffM
  let F := (gPrimaryNormSet n).filter (fun z => gLambda z ≠ 0)
  have hsum : ∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval χ z * gAngleCharM m z =
      ∑ z ∈ F, (gLambda z : ℂ) * gCharEval χ z * gAngleCharM m z := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => by by_cases h : gLambda z = 0 <;> simp [h]
  rw [hsum]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  calc ‖∑ z ∈ F, (gLambda z : ℂ) * gCharEval χ z * gAngleCharM m z‖
      ≤ ∑ z ∈ F, ‖(gLambda z : ℂ) * gCharEval χ z * gAngleCharM m z‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ F, Real.log (n : ℝ) := by
        refine Finset.sum_le_sum fun z hz => ?_
        rcases mem_gPrimaryNormSet.1 (Finset.mem_filter.1 hz).1 with ⟨hzp, hzn⟩
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg z)]
        have hle := gLambda_le_log_gnorm (isPrimary_ne_zero hzp)
        rw [hzn] at hle
        have h12 : ‖gCharEval χ z‖ * ‖gAngleCharM m z‖ ≤ 1 :=
          (mul_le_mul (norm_gCharEval_le_one hd χ z) (norm_gAngleCharM_le_one m z)
            (norm_nonneg _) zero_le_one).trans (by norm_num)
        rw [mul_assoc]
        exact (mul_le_of_le_one_right (gLambda_nonneg z) h12).trans hle
    _ = (F.card : ℝ) * Real.log (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_gLambda_ne_zero_norm_le_two n) hlog_nn

lemma norm_gGrossenLogCoeffM_le {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (m : ℤ) (n : ℕ) :
    ‖gGrossenLogCoeffM χ m n‖ ≤ 2 := by
  unfold gGrossenLogCoeffM
  split_ifs with h
  · norm_num
  · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog, div_le_iff₀ hlog]
    exact norm_gGrossenPrimeCoeffM_le hd χ m n

lemma LSeriesSummable_gGrossenDirCoeffM {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (m : ℤ)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (gGrossenDirCoeffM χ m) s := by
  refine (LSeriesSummable_gRepCount hs).norm.of_norm_bounded fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_gGrossenDirCoeffM_le hd χ m n) (norm_nonneg _)

lemma LSeriesSummable_gGrossenLogCoeffM {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (m : ℤ)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (gGrossenLogCoeffM χ m) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 2) (fun n _ => norm_gGrossenLogCoeffM_le hd χ m n) hs

lemma LSeriesSummable_gGrossenPrimeCoeffM {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (m : ℤ)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (gGrossenPrimeCoeffM χ m) s := by
  have habs : LSeries.abscissaOfAbsConv (gGrossenLogCoeffM χ m) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun _ hz =>
      LSeriesSummable_gGrossenLogCoeffM hd χ m hz)
  have hlog := LSeriesSummable_logMul_of_lt_re (f := gGrossenLogCoeffM χ m)
    (lt_of_le_of_lt habs (by exact_mod_cast hs))
  refine (LSeriesSummable_congr s fun {n} hn => ?_).2 hlog
  simp only [LSeries.logMul, gGrossenLogCoeffM]
  by_cases h1 : n = 1
  · subst h1; simp [gGrossenPrimeCoeffM_one]
  · rw [ite_eq_right (by omega : ¬ n ≤ 1)]
    have hlogne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hclog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
    rw [hclog]; field_simp [hlogne]

lemma gGrossenPrimeCoeffM_conv_dirCoeffM {d : GaussianInt} {m : ℤ} {χ : GaussianChar d}
    (hc : IsCompatChar m χ) :
    LSeries.convolution (gGrossenPrimeCoeffM χ m) (gGrossenDirCoeffM χ m) =
      LSeries.logMul (gGrossenDirCoeffM χ m) := by
  ext n
  have hconv := gPrimaryNormSet_conv
    (fun x => (gLambda x : ℂ) * gCharEval χ x * gAngleCharM m x)
    (fun y => gCharEval χ y * gAngleCharM m y) n
  change LSeries.convolution (gGrossenPrimeCoeffM χ m) (gGrossenDirCoeffM χ m) n = _ at hconv
  rw [hconv]
  have hrew : ∀ z ∈ gPrimaryNormSet n,
      ∑ e ∈ gDivisors z,
        ((gLambda e : ℂ) * gCharEval χ e * gAngleCharM m e) *
          (gCharEval χ (primary (z / e)) * gAngleCharM m (primary (z / e))) =
        (Real.log (n : ℝ) : ℂ) * (gCharEval χ z * gAngleCharM m z) := by
    intro z hz
    rcases mem_gPrimaryNormSet.1 hz with ⟨hzp, hzn⟩
    have hterm : ∀ e ∈ gDivisors z,
        ((gLambda e : ℂ) * gCharEval χ e * gAngleCharM m e) *
          (gCharEval χ (primary (z / e)) * gAngleCharM m (primary (z / e))) =
        (gLambda e : ℂ) * (gCharEval χ z * gAngleCharM m z) := by
      intro e hde
      have hmul : (gCharEval χ e * gAngleCharM m e) *
          (gCharEval χ (primary (z / e)) * gAngleCharM m (primary (z / e))) =
          gCharEval χ z * gAngleCharM m z := by
        rw [isCompatChar_primary hc (z / e)]
        calc (gCharEval χ e * gAngleCharM m e) * (gCharEval χ (z / e) * gAngleCharM m (z / e))
            = (gCharEval χ e * gCharEval χ (z / e)) * (gAngleCharM m e * gAngleCharM m (z / e)) := by ring
          _ = gCharEval χ (e * (z / e)) * gAngleCharM m (e * (z / e)) := by
                rw [gCharEval_mul, gAngleCharM_mul]
          _ = gCharEval χ z * gAngleCharM m z := by
                have hdvd := (mem_gDivisors.1 hde).2.2
                have hene : e ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hde).2.1
                rw [EuclideanDomain.mul_div_cancel' hene hdvd]
      calc ((gLambda e : ℂ) * gCharEval χ e * gAngleCharM m e) *
            (gCharEval χ (primary (z / e)) * gAngleCharM m (primary (z / e)))
          = (gLambda e : ℂ) * ((gCharEval χ e * gAngleCharM m e) *
              (gCharEval χ (primary (z / e)) * gAngleCharM m (primary (z / e)))) := by ring
        _ = (gLambda e : ℂ) * (gCharEval χ z * gAngleCharM m z) := by rw [hmul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hlam : (∑ e ∈ gDivisors z, (gLambda e : ℂ)) = (Real.log (n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum, sum_gDivisors_gLambda (isPrimary_ne_zero hzp), hzn]
    rw [hlam]
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
  change (Real.log (n : ℝ) : ℂ) * gGrossenDirCoeffM χ m n =
    Complex.log (n : ℂ) * gGrossenDirCoeffM χ m n
  by_cases hn0 : n = 0
  · subst hn0; simp [gGrossenDirCoeffM_zero]
  · rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]

lemma LSeries_gGrossenDirCoeffM_eq_exp {d : GaussianInt} (hd : d ≠ 0) {m : ℤ}
    {χ : GaussianChar d} (hc : IsCompatChar m χ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (gGrossenDirCoeffM χ m) s = Complex.exp (LSeries (gGrossenLogCoeffM χ m) s) := by
  have habsD : LSeries.abscissaOfAbsConv (gGrossenDirCoeffM χ m) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hz =>
      LSeriesSummable_gGrossenDirCoeffM hd χ m hz
  have habsL : LSeries.abscissaOfAbsConv (gGrossenLogCoeffM χ m) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hz =>
      LSeriesSummable_gGrossenLogCoeffM hd χ m hz
  let H : ℂ → ℂ := fun z =>
    LSeries (gGrossenDirCoeffM χ m) z * Complex.exp (-LSeries (gGrossenLogCoeffM χ m) z)
  have hderiv_zero : ∀ z ∈ {w : ℂ | 1 < w.re}, deriv H z = 0 := by
    intro z hz
    have habs1 : LSeries.abscissaOfAbsConv (gGrossenDirCoeffM χ m) < (z.re : EReal) :=
      lt_of_le_of_lt habsD (by exact_mod_cast hz)
    have habs2 : LSeries.abscissaOfAbsConv (gGrossenLogCoeffM χ m) < (z.re : EReal) :=
      lt_of_le_of_lt habsL (by exact_mod_cast hz)
    have hdH : HasDerivAt H
        ((-LSeries (LSeries.logMul (gGrossenDirCoeffM χ m)) z) * Complex.exp (-LSeries (gGrossenLogCoeffM χ m) z) +
          LSeries (gGrossenDirCoeffM χ m) z *
            (Complex.exp (-LSeries (gGrossenLogCoeffM χ m) z) * (- -LSeries (LSeries.logMul (gGrossenLogCoeffM χ m)) z))) z :=
      (LSeries_hasDerivAt habs1).mul (LSeries_hasDerivAt habs2).neg.cexp
    rw [hdH.deriv]
    have hlog_eq : LSeries (LSeries.logMul (gGrossenLogCoeffM χ m)) z = LSeries (gGrossenPrimeCoeffM χ m) z := by
      refine LSeries_congr (fun {n} hn => ?_) z
      simp only [LSeries.logMul, gGrossenLogCoeffM]
      by_cases h1 : n = 1
      · subst h1; simp [gGrossenPrimeCoeffM_one]
      · rw [ite_eq_right (by omega : ¬ n ≤ 1)]
        have hlogne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
        have hclog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
        rw [hclog]; field_simp [hlogne]
    have hconv : LSeries (LSeries.logMul (gGrossenDirCoeffM χ m)) z =
        LSeries (gGrossenPrimeCoeffM χ m) z * LSeries (gGrossenDirCoeffM χ m) z := by
      rw [← gGrossenPrimeCoeffM_conv_dirCoeffM hc]
      exact LSeries_convolution' (LSeriesSummable_gGrossenPrimeCoeffM hd χ m hz)
        (LSeriesSummable_gGrossenDirCoeffM hd χ m hz)
    rw [hlog_eq, hconv]; ring
  have hopen_set : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv_set : Convex ℝ {w : ℂ | 1 < w.re} := convex_halfSpace_re_gt 1
  have hdiff : DifferentiableOn ℂ H {w : ℂ | 1 < w.re} := fun z hz =>
    ((LSeries_hasDerivAt (lt_of_le_of_lt habsD (by exact_mod_cast hz))).differentiableAt.mul
      (LSeries_hasDerivAt (lt_of_le_of_lt habsL (by exact_mod_cast hz))).differentiableAt.neg.cexp).differentiableWithinAt
  have hconst : ∀ z ∈ {w : ℂ | 1 < w.re}, H z = H 2 := fun z hz =>
    hopen_set.is_const_of_deriv_eq_zero hconv_set.isPreconnected hdiff hderiv_zero hz (by norm_num)
  have htend : Tendsto (fun x : ℝ => H (x : ℂ)) atTop (𝓝 1) := by
    have h1 := LSeries.tendsto_atTop (f := gGrossenDirCoeffM χ m) (lt_of_le_of_lt habsD (EReal.coe_lt_top 1))
    have h2 := LSeries.tendsto_atTop (f := gGrossenLogCoeffM χ m) (lt_of_le_of_lt habsL (EReal.coe_lt_top 1))
    rw [gGrossenDirCoeffM_one] at h1
    have hL1 : gGrossenLogCoeffM χ m 1 = 0 := by simp [gGrossenLogCoeffM]
    rw [hL1] at h2
    have h3 : Tendsto (fun x : ℝ => Complex.exp (-LSeries (gGrossenLogCoeffM χ m) (x : ℂ))) atTop
        (𝓝 (Complex.exp (-0))) := (Complex.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp h2
    simpa only [neg_zero, Complex.exp_zero, mul_one] using h1.mul h3
  have hev_const : ∀ᶠ x : ℝ in atTop, H (x : ℂ) = H 2 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact hconst (x : ℂ) (by simpa using hx)
  have hH2 : H 2 = 1 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hev_const.mono fun _ h => h.symm)) htend
  have hHs : H s = 1 := (hconst s hs).trans hH2
  dsimp [H] at hHs
  calc LSeries (gGrossenDirCoeffM χ m) s
      = (LSeries (gGrossenDirCoeffM χ m) s * Complex.exp (-LSeries (gGrossenLogCoeffM χ m) s)) *
          Complex.exp (LSeries (gGrossenLogCoeffM χ m) s) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp (LSeries (gGrossenLogCoeffM χ m) s) := by rw [hHs, one_mul]

lemma gGrossenLSeriesM_three_four_one {d : GaussianInt} (hd : d ≠ 0) {m : ℤ}
    {χ : GaussianChar d} (hc : IsCompatChar m χ) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖LSeries (gDirCoeff (1 : GaussianChar d)) (σ : ℂ)‖ ^ 3 *
      ‖LSeries (gGrossenDirCoeffM χ m) ((σ : ℂ) + I * t)‖ ^ 4 *
      ‖LSeries (gGrossenDirCoeffM (χ ^ 2) (2 * m)) ((σ : ℂ) + 2 * I * t)‖ := by
  have hσ_c : 1 < (σ : ℂ).re := by simpa using hσ
  have hσt_c : 1 < ((σ : ℂ) + I * t).re := by simp [hσ]
  have hσ2t_c : 1 < ((σ : ℂ) + 2 * I * t).re := by simp [hσ]
  rw [LSeries_gDirCoeff_eq_exp_gLogCoeff hd isEvenChar_one hσ_c,
    LSeries_gGrossenDirCoeffM_eq_exp hd hc hσt_c,
    LSeries_gGrossenDirCoeffM_eq_exp hd (isCompatChar_sq hc) hσ2t_c,
    Complex.norm_exp, Complex.norm_exp, Complex.norm_exp,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  refine Real.one_le_exp ?_
  have hs1 := (LSeriesSummable_gLogCoeff hd (1 : GaussianChar d) hσ_c)
  have hs2 := (LSeriesSummable_gGrossenLogCoeffM hd χ m hσt_c)
  have hs3 := (LSeriesSummable_gGrossenLogCoeffM hd (χ ^ 2) (2 * m) hσ2t_c)
  have hre1 : (LSeries (gLogCoeff (1 : GaussianChar d)) (σ : ℂ)).re =
      ∑' n : ℕ, (LSeries.term (gLogCoeff (1 : GaussianChar d)) (σ : ℂ) n).re :=
    Complex.re_tsum hs1
  have hre2 : (LSeries (gGrossenLogCoeffM χ m) ((σ : ℂ) + I * t)).re =
      ∑' n : ℕ, (LSeries.term (gGrossenLogCoeffM χ m) ((σ : ℂ) + I * t) n).re :=
    Complex.re_tsum hs2
  have hre3 : (LSeries (gGrossenLogCoeffM (χ ^ 2) (2 * m)) ((σ : ℂ) + 2 * I * t)).re =
      ∑' n : ℕ, (LSeries.term (gGrossenLogCoeffM (χ ^ 2) (2 * m)) ((σ : ℂ) + 2 * I * t) n).re :=
    Complex.re_tsum hs3
  rw [hre1, hre2, hre3]
  simp only [Nat.cast_ofNat]
  have hr1 : Summable (fun n : ℕ => (LSeries.term (gLogCoeff (1 : GaussianChar d)) (σ : ℂ) n).re) :=
    (Complex.reCLM.summable hs1)
  have hr2 : Summable (fun n : ℕ => (LSeries.term (gGrossenLogCoeffM χ m) ((σ : ℂ) + I * t) n).re) :=
    (Complex.reCLM.summable hs2)
  have hr3 : Summable (fun n : ℕ => (LSeries.term (gGrossenLogCoeffM (χ ^ 2) (2 * m)) ((σ : ℂ) + 2 * I * t) n).re) :=
    (Complex.reCLM.summable hs3)
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hr1.mul_left 3).tsum_add (hr2.mul_left 4),
    ← ((hr1.mul_left 3).add (hr2.mul_left 4)).tsum_add hr3]
  refine tsum_nonneg fun n => ?_
  by_cases hn1 : n ≤ 1
  · interval_cases n <;> simp [LSeries.term, gLogCoeff, gGrossenLogCoeffM]
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  simp only [LSeries.term_of_ne_zero hn0, gLogCoeff, gGrossenLogCoeffM, ite_eq_right hn1,
    gPrimeCoeff, gGrossenPrimeCoeffM]
  have hpow1 : (n : ℂ) ^ (-(σ : ℂ)) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hnpos.le]
  have hpow2 : (n : ℂ) ^ (-((σ : ℂ) + I * t)) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * t)) := by
    rw [neg_add, Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hn0), hpow1]
  have hpow3 : (n : ℂ) ^ (-((σ : ℂ) + 2 * I * t)) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℂ) ^ (-(I * t))) ^ 2 := by
    rw [show -((σ : ℂ) + 2 * I * t) = -(σ : ℂ) + (-(I * t) + -(I * t)) by ring,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hn0),
      Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hn0), hpow1, sq]
  have hphase_norm : ‖(n : ℂ) ^ (-(I * t))‖ = 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
    simp
  have hdiv_pow : ∀ (w s : ℂ), w / (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ s =
      (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * (w * (n : ℂ) ^ (-s)) := fun w s => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← Complex.cpow_neg, Complex.ofReal_inv]; ring
  rw [hdiv_pow, hdiv_pow, hdiv_pow, hpow1, hpow2, hpow3]
  have hre_scale : ∀ (r : ℝ) (w : ℂ), (((r : ℝ) : ℂ) * w).re = r * w.re := fun r w => by simp
  have hsum_re : ∀ (f : GaussianInt → ℂ),
      (∑ z ∈ gPrimaryNormSet n, f z).re = ∑ z ∈ gPrimaryNormSet n, (f z).re := fun f => by
    simp [Complex.re_sum]
  have heq1 : ((((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) *
      ((∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval (1 : GaussianChar d) z) *
        (((n : ℝ) ^ (-σ) : ℝ) : ℂ))).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z * (gCharEval (1 : GaussianChar d) z).re := by
    rw [show (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) *
        ((∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval (1 : GaussianChar d) z) *
          (((n : ℝ) ^ (-σ) : ℝ) : ℂ)) =
      ((((n : ℝ) ^ (-σ) / Real.log (n : ℝ) : ℝ) : ℂ)) *
        ∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval (1 : GaussianChar d) z by
      rw [Complex.ofReal_div, div_eq_mul_inv, Complex.ofReal_inv]; ring, hre_scale, hsum_re]
    congr 1; refine Finset.sum_congr rfl fun z _ => by simp
  have heq2 : ((((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) *
      ((∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval χ z * gAngleCharM m z) *
        ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * t))))).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z * (gCharEval χ z * gAngleCharM m z * (n : ℂ) ^ (-(I * t))).re := by
    have hinner : (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) *
        ((∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval χ z * gAngleCharM m z) *
          ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * t)))) =
        ((((n : ℝ) ^ (-σ) / Real.log (n : ℝ) : ℝ) : ℂ)) *
          ∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * (gCharEval χ z * gAngleCharM m z * (n : ℂ) ^ (-(I * t))) := by
      rw [Complex.ofReal_div, div_eq_mul_inv, Complex.ofReal_inv, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hinner, hre_scale, hsum_re]
    congr 1; refine Finset.sum_congr rfl fun z _ => by simp
  have heq3 : ((((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) *
      ((∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval (χ ^ 2) z * gAngleCharM (2 * m) z) *
        ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℂ) ^ (-(I * t))) ^ 2))).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z * ((gCharEval χ z * gAngleCharM m z * (n : ℂ) ^ (-(I * t))) ^ 2).re := by
    have hinner : (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) *
        ((∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval (χ ^ 2) z * gAngleCharM (2 * m) z) *
          ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℂ) ^ (-(I * t))) ^ 2)) =
        ((((n : ℝ) ^ (-σ) / Real.log (n : ℝ) : ℝ) : ℂ)) *
          ∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * ((gCharEval χ z * gAngleCharM m z * (n : ℂ) ^ (-(I * t))) ^ 2) := by
      rw [Complex.ofReal_div, div_eq_mul_inv, Complex.ofReal_inv, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hch2 : gCharEval (χ ^ 2) z = gCharEval χ z * gCharEval χ z := by
        unfold gCharEval; rw [sq, MulChar.mul_apply]
      rw [hch2, ← gAngleCharM_sq]; ring
    rw [hinner, hre_scale, hsum_re]
    congr 1; refine Finset.sum_congr rfl fun z _ => by simp
  rw [heq1, heq2, heq3]
  have hcomb : (3 : ℝ) * (((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z * (gCharEval (1 : GaussianChar d) z).re) +
      (4 : ℝ) * (((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z * (gCharEval χ z * gAngleCharM m z * (n : ℂ) ^ (-(I * t))).re) +
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z * ((gCharEval χ z * gAngleCharM m z * (n : ℂ) ^ (-(I * t))) ^ 2).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z *
          (3 * (gCharEval (1 : GaussianChar d) z).re +
           4 * (gCharEval χ z * gAngleCharM m z * (n : ℂ) ^ (-(I * t))).re +
           ((gCharEval χ z * gAngleCharM m z * (n : ℂ) ^ (-(I * t))) ^ 2).re) := by
    rw [← mul_assoc 3, ← mul_assoc 4, mul_comm 3 ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)),
      mul_comm 4 ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)), mul_assoc, mul_assoc, ← mul_add, ← mul_add]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hcomb]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => mul_nonneg (gLambda_nonneg z) ?_)
  by_cases hcop : IsCoprime z d
  · have h1 : (gCharEval (1 : GaussianChar d) z).re = 1 := by
      unfold gCharEval; rw [MulChar.one_apply (isUnit_gModMk_iff.2 hcop)]; simp
    set u : ℂ := gCharEval χ z * gAngleCharM m z * (n : ℂ) ^ (-(I * t))
    have hu : ‖u‖ ≤ 1 := by
      dsimp [u]; rw [norm_mul, norm_mul, hphase_norm, mul_one]
      exact (mul_le_mul (norm_gCharEval_le_one hd χ z) (norm_gAngleCharM_le_one m z)
        (norm_nonneg _) zero_le_one).trans (by norm_num)
    have hsq : u.re ^ 2 + u.im ^ 2 ≤ 1 := by
      have hn2 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith only [hu, norm_nonneg u, hn2]
    have hu2 : (u ^ 2).re = u.re ^ 2 - u.im ^ 2 := by rw [sq, Complex.mul_re]; ring
    rw [h1, hu2]; nlinarith only [hsq, sq_nonneg (u.re + 1)]
  · have h1 : gCharEval (1 : GaussianChar d) z = 0 := gCharEval_eq_zero_of_not_isCoprime _ hcop
    have h2 : gCharEval χ z = 0 := gCharEval_eq_zero_of_not_isCoprime _ hcop
    simp [h1, h2]

set_option maxHeartbeats 800000 in
/-- 2D character sum bound for `¬ 4 ∣ m` and compatible `χ` (`IsCompatChar m χ`, hence `χ ≠ 1`). -/
theorem norm_gGrossenDirSumM_le {d : GaussianInt} (hd : d ≠ 0) {m : ℤ}
    (hm : ¬ (4 : ℤ) ∣ m) {χ : GaussianChar d} (hc : IsCompatChar m χ) (X : ℕ) :
    ‖gGrossenDirSumM χ m X‖ ≤ 1000 * ((m.natAbs : ℝ) + 1) * (gnorm d : ℝ) * Real.sqrt (X : ℝ) := by
  have hχ : χ ≠ 1 := isCompatChar_ne_one_of_not_four_dvd hm hc
  let D : ℕ := gnorm d
  have hDpos : 0 < D := (gnorm_pos_iff d).2 hd
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  by_cases hX0 : X = 0
  · subst hX0
    have hemp : gPrimaryBall 0 = ∅ := by
      ext z; simp only [mem_gPrimaryBall, Finset.notMem_empty, iff_false, not_and]
      intro hp _; have := (gnorm_pos_iff z).2 (isPrimary_ne_zero hp); omega
    simp [gGrossenDirSumM, hemp]
  have hX1 : 1 ≤ X := Nat.pos_of_ne_zero hX0
  have hXR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hrtX : (0 : ℝ) < Real.sqrt (X : ℝ) := Real.sqrt_pos.2 hXR
  by_cases hsmall : (X : ℝ) ≤ (8 * (D : ℝ)) ^ 2
  · have htriv : ‖gGrossenDirSumM χ m X‖ ≤ 20 * (X : ℝ) := by
      unfold gGrossenDirSumM
      calc ‖∑ z ∈ gPrimaryBall X, gCharEval χ z * gAngleCharM m z‖
          ≤ ∑ z ∈ gPrimaryBall X, ‖gCharEval χ z * gAngleCharM m z‖ := norm_sum_le _ _
        _ ≤ ∑ _z ∈ gPrimaryBall X, (1 : ℝ) := Finset.sum_le_sum fun z _ => by
              rw [norm_mul]
              exact (mul_le_mul (norm_gCharEval_le_one hd χ z) (norm_gAngleCharM_le_one m z)
                (norm_nonneg _) zero_le_one).trans (by norm_num)
        _ = ((gPrimaryBall X).card : ℝ) := by simp
        _ ≤ 20 * (X : ℝ) := card_gPrimaryBall_le_twenty hX1
    have hrt : Real.sqrt (X : ℝ) ≤ 8 * (D : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 8 * (D : ℝ))]; exact Real.sqrt_le_sqrt hsmall
    have hXle : (X : ℝ) ≤ 8 * (D : ℝ) * Real.sqrt (X : ℝ) := by
      calc (X : ℝ) = Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) := (Real.mul_self_sqrt hXR.le).symm
        _ ≤ (8 * (D : ℝ)) * Real.sqrt (X : ℝ) := mul_le_mul_of_nonneg_right hrt hrtX.le
    have hm1 : (1 : ℝ) ≤ (m.natAbs : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m.natAbs]
    calc ‖gGrossenDirSumM χ m X‖ ≤ 20 * (X : ℝ) := htriv
      _ ≤ 20 * (8 * (D : ℝ) * Real.sqrt (X : ℝ)) := mul_le_mul_of_nonneg_left hXle (by norm_num)
      _ = 160 * (D : ℝ) * Real.sqrt (X : ℝ) := by ring
      _ ≤ 1000 * ((m.natAbs : ℝ) + 1) * (D : ℝ) * Real.sqrt (X : ℝ) := by nlinarith
  push Not at hsmall
  have h8D : 8 * (D : ℝ) < Real.sqrt (X : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 8 * (D : ℝ))]
    exact Real.sqrt_lt_sqrt (by positivity) hsmall
  have h4eq : (4 : ℂ) * gGrossenDirSumM χ m X = ∑ z ∈ gBallPos X, gCharEval χ z * gAngleCharM m z := by
    unfold gGrossenDirSumM
    symm
    rw [sum_gBallPos_eq_sum_units_primary]
    have hinner : ∀ u ∈ gUnits,
        ∑ a ∈ gPrimaryBall X, gCharEval χ (u * a) * gAngleCharM m (u * a) =
        ∑ a ∈ gPrimaryBall X, gCharEval χ a * gAngleCharM m a := fun u hu => by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [gCharEval_mul, gAngleCharM_mul]
      calc (gCharEval χ u * gCharEval χ a) * (gAngleCharM m u * gAngleCharM m a)
          = (gCharEval χ u * gAngleCharM m u) * (gCharEval χ a * gAngleCharM m a) := by ring
        _ = gCharEval χ a * gAngleCharM m a := by rw [isCompatChar_unit hc ((mem_gUnits_iff u).1 hu), one_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_gUnits, nsmul_eq_mul]; norm_num
  let R : ℝ := Real.sqrt (X : ℝ) / (D : ℝ)
  have hR8 : 8 < R := (lt_div_iff₀ hDR).2 h8D
  let M : ℕ := ⌊R⌋₊ + 1
  have hRM : R ≤ (M : ℝ) := by dsimp [M]; push_cast; linarith [Nat.lt_floor_add_one R]
  have hMle : (M : ℝ) ≤ 2 * R := by
    dsimp [M]; push_cast; linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ R)]
  let Grid : Finset (ℤ × ℤ) :=
    Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
  let IntGrid : Finset (ℤ × ℤ) :=
    Grid.filter (fun p => 4 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ (R - 2) ^ 2)
  let sqOf (p : ℤ × ℤ) : Finset GaussianInt :=
    (Finset.range D ×ˢ Finset.range D).image
      (fun ab => (⟨p.1 * (D : ℤ) + (ab.1 : ℤ), p.2 * (D : ℤ) + (ab.2 : ℤ)⟩ : GaussianInt))
  have hsq_disj : Set.PairwiseDisjoint (IntGrid : Set (ℤ × ℤ)) sqOf := by
    intro p1 _ p2 _ hne
    change Disjoint (sqOf p1) (sqOf p2)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.1 hz1 with ⟨ab1, hab1, heq1⟩
    rcases Finset.mem_image.1 hz2 with ⟨ab2, hab2, heq2⟩
    have ha1 : ab1.1 < D := Finset.mem_range.1 (Finset.mem_product.1 hab1).1
    have hb1 : ab1.2 < D := Finset.mem_range.1 (Finset.mem_product.1 hab1).2
    have ha2 : ab2.1 < D := Finset.mem_range.1 (Finset.mem_product.1 hab2).1
    have hb2 : ab2.2 < D := Finset.mem_range.1 (Finset.mem_product.1 hab2).2
    have hre : p1.1 * (D : ℤ) + (ab1.1 : ℤ) = p2.1 * (D : ℤ) + (ab2.1 : ℤ) := by
      have := congrArg Zsqrtd.re (heq1.trans heq2.symm); simpa using this
    have him : p1.2 * (D : ℤ) + (ab1.2 : ℤ) = p2.2 * (D : ℤ) + (ab2.2 : ℤ) := by
      have := congrArg Zsqrtd.im (heq1.trans heq2.symm); simpa using this
    exact hne (Prod.ext (by nlinarith) (by nlinarith))
  let IntPts : Finset GaussianInt := IntGrid.biUnion sqOf
  have hInt_sub : IntPts ⊆ gBallPos X := by
    intro z hz
    rcases Finset.mem_biUnion.1 hz with ⟨p, hp, hzp⟩
    rcases Finset.mem_filter.1 hp with ⟨_, hlo, hhi⟩
    rcases Finset.mem_image.1 hzp with ⟨ab, hab, rfl⟩
    have ha : (ab.1 : ℝ) < (D : ℝ) := by exact_mod_cast Finset.mem_range.1 (Finset.mem_product.1 hab).1
    have hb : (ab.2 : ℝ) < (D : ℝ) := by exact_mod_cast Finset.mem_range.1 (Finset.mem_product.1 hab).2
    let z0 : GaussianInt := ⟨p.1 * (D : ℤ), p.2 * (D : ℤ)⟩
    let z1 : GaussianInt := ⟨p.1 * (D : ℤ) + (ab.1 : ℤ), p.2 * (D : ℤ) + (ab.2 : ℤ)⟩
    have hdiff_norm : ‖gToC z1 - gToC z0‖ ≤ Real.sqrt 2 * (D : ℝ) := by
      have hsq : ‖gToC z1 - gToC z0‖ ^ 2 ≤ (Real.sqrt 2 * (D : ℝ)) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, gToC_re, gToC_im, z1, z0]
        push_cast; rw [mul_pow, Real.sq_sqrt (by norm_num)]
        nlinarith [Nat.cast_nonneg (α := ℝ) ab.1, Nat.cast_nonneg (α := ℝ) ab.2]
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
    have hz0_norm : ‖gToC z0‖ = (D : ℝ) * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
      rw [norm_gToC_eq_sqrt]
      have hgn : (gnorm z0 : ℝ) = (D : ℝ) ^ 2 * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
        rw [gnorm_eq_real]; dsimp [z0]; push_cast; ring
      rw [hgn, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hDR.le]
    have hlo_r : 2 ≤ Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hlo)
    have hhi_r : Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ R - 2 := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ R - 2)]; exact Real.sqrt_le_sqrt hhi
    have hrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hne : z1 ≠ 0 := by
      intro h0
      have htri := norm_add_le (gToC z0 - gToC z1) (gToC z1)
      rw [sub_add_cancel, norm_sub_rev] at htri
      have hgz1 : ‖gToC z1‖ = 0 := by rw [h0, gToC_zero, norm_zero]
      rw [hgz1, add_zero] at htri
      have : 2 * (D : ℝ) ≤ Real.sqrt 2 * (D : ℝ) :=
        (by rw [hz0_norm]; nlinarith : 2 * (D : ℝ) ≤ ‖gToC z0‖).trans (htri.trans hdiff_norm)
      nlinarith
    have hleX : gnorm z1 ≤ X := by
      have htri : ‖gToC z1‖ ≤ Real.sqrt (X : ℝ) := by
        calc ‖gToC z1‖ = ‖(gToC z1 - gToC z0) + gToC z0‖ := by ring_nf
          _ ≤ ‖gToC z1 - gToC z0‖ + ‖gToC z0‖ := norm_add_le _ _
          _ ≤ Real.sqrt 2 * (D : ℝ) + (D : ℝ) * (R - 2) := by
              rw [hz0_norm]; linarith [mul_le_mul_of_nonneg_left hhi_r hDR.le]
          _ ≤ 2 * (D : ℝ) + (D : ℝ) * (R - 2) := by nlinarith
          _ = (D : ℝ) * R := by ring
          _ = Real.sqrt (X : ℝ) := mul_div_cancel₀ _ hDR.ne'
      have hsq : (gnorm z1 : ℝ) ≤ (X : ℝ) := by
        rw [← norm_gToC_sq, ← Real.sq_sqrt hXR.le]; exact pow_le_pow_left₀ (norm_nonneg _) htri 2
      exact_mod_cast hsq
    exact mem_gBallPos.2 ⟨hne, hleX⟩
  have hsplit : ∑ z ∈ gBallPos X, gCharEval χ z * gAngleCharM m z =
      (∑ z ∈ IntPts, gCharEval χ z * gAngleCharM m z) +
      (∑ z ∈ gBallPos X \ IntPts, gCharEval χ z * gAngleCharM m z) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hInt_sub]
  have hInt_bd : ‖∑ z ∈ IntPts, gCharEval χ z * gAngleCharM m z‖ ≤
      100 * (m.natAbs : ℝ) * (D : ℝ) * Real.sqrt (X : ℝ) := by
    rw [Finset.sum_biUnion hsq_disj]
    have hper_sq : ∀ p ∈ IntGrid,
        ‖∑ z ∈ sqOf p, gCharEval χ z * gAngleCharM m z‖ ≤
          4 * (m.natAbs : ℝ) * (D : ℝ) ^ 2 / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨_, hlo, _⟩
      let z0 : GaussianInt := ⟨p.1 * (D : ℤ), p.2 * (D : ℤ)⟩
      have hz0_ne : z0 ≠ 0 := by
        intro h0
        have hDne : (D : ℤ) ≠ 0 := by exact_mod_cast hDpos.ne'
        have hp1 : p.1 = 0 := (mul_eq_zero.1 (congrArg Zsqrtd.re h0)).resolve_right hDne
        have hp2 : p.2 = 0 := (mul_eq_zero.1 (congrArg Zsqrtd.im h0)).resolve_right hDne
        rw [hp1, hp2] at hlo; norm_num at hlo
      have hz0_norm : ‖gToC z0‖ = (D : ℝ) * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
        rw [norm_gToC_eq_sqrt]
        have hgn : (gnorm z0 : ℝ) = (D : ℝ) ^ 2 * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
          rw [gnorm_eq_real]; dsimp [z0]; push_cast; ring
        rw [hgn, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hDR.le]
      have hsq_sum : ∑ z ∈ sqOf p, gCharEval χ z * gAngleCharM m z =
          ∑ a ∈ Finset.range D, ∑ b ∈ Finset.range D,
            gCharEval χ ⟨p.1 * (D : ℤ) + (a : ℤ), p.2 * (D : ℤ) + (b : ℤ)⟩ *
              (gAngleCharM m ⟨p.1 * (D : ℤ) + (a : ℤ), p.2 * (D : ℤ) + (b : ℤ)⟩ -
                gAngleCharM m z0) := by
        have hinj : Set.InjOn
            (fun ab : ℕ × ℕ => (⟨p.1 * (D : ℤ) + (ab.1 : ℤ), p.2 * (D : ℤ) + (ab.2 : ℤ)⟩ : GaussianInt))
            ((Finset.range D ×ˢ Finset.range D : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := fun ab1 _ ab2 _ heq => by
          have h1 := congrArg Zsqrtd.re heq; have h2 := congrArg Zsqrtd.im heq
          dsimp only at h1 h2; exact Prod.ext (by omega) (by omega)
        rw [Finset.sum_image hinj, Finset.sum_product]
        have hzero : ∑ a ∈ Finset.range D, ∑ b ∈ Finset.range D,
            gCharEval χ ⟨p.1 * (D : ℤ) + (a : ℤ), p.2 * (D : ℤ) + (b : ℤ)⟩ * gAngleCharM m z0 = 0 := by
          simp_rw [← Finset.sum_mul]; rw [sum_gCharEval_square_eq_zero hd hχ p.1 p.2, zero_mul]
        rw [← sub_zero (∑ a ∈ Finset.range D, _), ← hzero, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsq_sum]
      calc ‖∑ a ∈ Finset.range D, ∑ b ∈ Finset.range D,
              gCharEval χ ⟨p.1 * (D : ℤ) + (a : ℤ), p.2 * (D : ℤ) + (b : ℤ)⟩ *
                (gAngleCharM m ⟨p.1 * (D : ℤ) + (a : ℤ), p.2 * (D : ℤ) + (b : ℤ)⟩ - gAngleCharM m z0)‖
          ≤ ∑ a ∈ Finset.range D, ∑ b ∈ Finset.range D,
              ‖gCharEval χ ⟨p.1 * (D : ℤ) + (a : ℤ), p.2 * (D : ℤ) + (b : ℤ)⟩ *
                (gAngleCharM m ⟨p.1 * (D : ℤ) + (a : ℤ), p.2 * (D : ℤ) + (b : ℤ)⟩ - gAngleCharM m z0)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ _a ∈ Finset.range D, ∑ _b ∈ Finset.range D,
              (4 * (m.natAbs : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
            let z1 : GaussianInt := ⟨p.1 * (D : ℤ) + (a : ℤ), p.2 * (D : ℤ) + (b : ℤ)⟩
            have hz1_ne : z1 ≠ 0 := (mem_gBallPos.1 (hInt_sub (Finset.mem_biUnion.2
              ⟨p, hp, Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩⟩))).1
            rw [norm_mul]
            have hdiff_norm : ‖gToC z0 - gToC z1‖ ≤ 2 * (D : ℝ) := by
              have ha' : (a : ℝ) < (D : ℝ) := by exact_mod_cast Finset.mem_range.1 ha
              have hb' : (b : ℝ) < (D : ℝ) := by exact_mod_cast Finset.mem_range.1 hb
              have hsq : ‖gToC z0 - gToC z1‖ ^ 2 ≤ (2 * (D : ℝ)) ^ 2 := by
                rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
                simp only [Complex.sub_re, Complex.sub_im, gToC_re, gToC_im, z1, z0]; push_cast
                nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
              exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
            have hlip : ‖gAngleCharM m z1 - gAngleCharM m z0‖ ≤
                4 * (m.natAbs : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
              rw [norm_sub_rev]; unfold gAngleCharM; rw [ite_eq_right hz0_ne, ite_eq_right hz1_ne]
              have h1 := angleCharM_lipschitz m ((gToC_ne_zero_iff z0).2 hz0_ne) ((gToC_ne_zero_iff z1).2 hz1_ne)
              calc ‖(angleUnit (gToC z0)) ^ m - (angleUnit (gToC z1)) ^ m‖
                  ≤ 2 * (m.natAbs : ℝ) * ‖gToC z0 - gToC z1‖ / ‖gToC z0‖ := h1
                _ ≤ 2 * (m.natAbs : ℝ) * (2 * (D : ℝ)) /
                      ((D : ℝ) * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
                    rw [hz0_norm]
                    exact div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hdiff_norm (by positivity)) (by positivity)
                _ = 4 * (m.natAbs : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
                    field_simp [hDR.ne']; ring
            exact (mul_le_of_le_one_left (norm_nonneg _) (norm_gCharEval_le_one hd χ z1)).trans hlip
        _ = 4 * (m.natAbs : ℝ) * (D : ℝ) ^ 2 / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hInt_sub_nz : IntGrid ⊆ Grid.filter (fun p => p ≠ (0, 0)) := fun p hp => by
      rcases Finset.mem_filter.1 hp with ⟨hG, hlo, _⟩
      refine Finset.mem_filter.2 ⟨hG, fun h0 => ?_⟩; rw [h0] at hlo; norm_num at hlo
    calc ‖∑ p ∈ IntGrid, ∑ z ∈ sqOf p, gCharEval χ z * gAngleCharM m z‖
        ≤ ∑ p ∈ IntGrid, ‖∑ z ∈ sqOf p, gCharEval χ z * gAngleCharM m z‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ IntGrid, (4 * (m.natAbs : ℝ) * (D : ℝ) ^ 2) *
            ((1 : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun p hp => (hper_sq p hp).trans_eq (by ring)
      _ = (4 * (m.natAbs : ℝ) * (D : ℝ) ^ 2) *
            ∑ p ∈ IntGrid, (1 : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by rw [← Finset.mul_sum]
      _ ≤ (4 * (m.natAbs : ℝ) * (D : ℝ) ^ 2) * (12 * (M : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.sum_le_sum_of_subset_of_nonneg hInt_sub_nz (fun _ _ _ => by positivity)).trans
            (sum_inv_hypot_grid_le M)
      _ ≤ (4 * (m.natAbs : ℝ) * (D : ℝ) ^ 2) * (12 * (2 * R)) := by gcongr
      _ = 96 * (m.natAbs : ℝ) * (D : ℝ) * ((D : ℝ) * R) := by ring
      _ = 96 * (m.natAbs : ℝ) * (D : ℝ) * Real.sqrt (X : ℝ) := by rw [mul_div_cancel₀ _ hDR.ne']
      _ ≤ 100 * (m.natAbs : ℝ) * (D : ℝ) * Real.sqrt (X : ℝ) := by nlinarith [show 0 ≤ (m.natAbs : ℝ) * (D : ℝ) * Real.sqrt (X : ℝ) by positivity]
  -- Boundary points gBallPos X \ IntPts
  let A_out : ℕ := ⌊(Real.sqrt (X : ℝ) - 4 * (D : ℝ)) ^ 2⌋₊
  have hRem_sub : gBallPos X \ IntPts ⊆
      gBall (16 * D ^ 2) ∪ (gBall X).filter (fun z => A_out < gnorm z) := by
    intro z hz
    rcases Finset.mem_sdiff.1 hz with ⟨hzB, hzNot⟩
    have hzgn : gnorm z ≤ X := (mem_gBallPos.1 hzB).2
    by_cases hlo : gnorm z ≤ 16 * D ^ 2
    · exact Finset.mem_union_left _ (mem_gBall.2 hlo)
    · push Not at hlo
      apply Finset.mem_union_right
      refine Finset.mem_filter.2 ⟨mem_gBall.2 hzgn, ?_⟩
      let q1 : ℤ := z.re / (D : ℤ)
      let q2 : ℤ := z.im / (D : ℤ)
      let r1 : ℤ := z.re % (D : ℤ)
      let r2 : ℤ := z.im % (D : ℤ)
      have hDZ : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hDpos
      have hr1_nn : 0 ≤ r1 := Int.emod_nonneg z.re hDZ.ne'
      have hr1_lt : r1 < (D : ℤ) := Int.emod_lt_of_pos z.re hDZ
      have hr2_nn : 0 ≤ r2 := Int.emod_nonneg z.im hDZ.ne'
      have hr2_lt : r2 < (D : ℤ) := Int.emod_lt_of_pos z.im hDZ
      have hre_eq : z.re = q1 * (D : ℤ) + r1 := by
        dsimp [q1, r1]; linarith [Int.mul_ediv_add_emod z.re (D : ℤ)]
      have him_eq : z.im = q2 * (D : ℤ) + r2 := by
        dsimp [q2, r2]; linarith [Int.mul_ediv_add_emod z.im (D : ℤ)]
      have hRM_lt : R < (M : ℝ) := by dsimp [M]; push_cast; exact Nat.lt_floor_add_one R
      have hq_grid : (q1, q2) ∈ Grid := by
        have hre_sq : (z.re : ℝ) ^ 2 ≤ (X : ℝ) := by
          have : (gnorm z : ℝ) ≤ (X : ℝ) := by exact_mod_cast hzgn
          rw [gnorm_eq_real] at this; linarith [sq_nonneg (z.im : ℝ)]
        have him_sq : (z.im : ℝ) ^ 2 ≤ (X : ℝ) := by
          have : (gnorm z : ℝ) ≤ (X : ℝ) := by exact_mod_cast hzgn
          rw [gnorm_eq_real] at this; linarith [sq_nonneg (z.re : ℝ)]
        have hre_abs : |(z.re : ℝ)| ≤ Real.sqrt (X : ℝ) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hre_sq
        have him_abs : |(z.im : ℝ)| ≤ Real.sqrt (X : ℝ) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt him_sq
        have hq1_le : |(q1 : ℝ)| ≤ (M : ℝ) := by
          have h1 : (q1 : ℝ) * (D : ℝ) = (z.re : ℝ) - (r1 : ℝ) := by exact_mod_cast (by linarith : q1 * (D : ℤ) = z.re - r1)
          have hq1_u : (q1 : ℝ) ≤ (M : ℝ) := by
            have : (q1 : ℝ) * (D : ℝ) ≤ Real.sqrt (X : ℝ) := by
              have : (0 : ℝ) ≤ (r1 : ℝ) := by exact_mod_cast hr1_nn
              linarith [(abs_le.1 hre_abs).2]
            exact ((le_div_iff₀ hDR).2 this).trans hRM
          have hq1_l : -(M : ℝ) ≤ (q1 : ℝ) := by
            have : -(Real.sqrt (X : ℝ) + (D : ℝ)) ≤ (q1 : ℝ) * (D : ℝ) := by
              have : (r1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hr1_lt.le
              linarith [(abs_le.1 hre_abs).1]
            have hq_ge : -(R + 1) ≤ (q1 : ℝ) := by
              have : -(R + 1) * (D : ℝ) = -(Real.sqrt (X : ℝ) + (D : ℝ)) := by
                dsimp [R]; field_simp [hDR.ne']
              nlinarith
            have hqZ : -(M : ℤ) - 1 < q1 := by exact_mod_cast (by linarith [hRM_lt] : -((M : ℝ) + 1) < (q1 : ℝ))
            exact_mod_cast (by omega : -(M : ℤ) ≤ q1)
          exact abs_le.2 ⟨hq1_l, hq1_u⟩
        have hq2_le : |(q2 : ℝ)| ≤ (M : ℝ) := by
          have h1 : (q2 : ℝ) * (D : ℝ) = (z.im : ℝ) - (r2 : ℝ) := by exact_mod_cast (by linarith : q2 * (D : ℤ) = z.im - r2)
          have hq2_u : (q2 : ℝ) ≤ (M : ℝ) := by
            have : (q2 : ℝ) * (D : ℝ) ≤ Real.sqrt (X : ℝ) := by
              have : (0 : ℝ) ≤ (r2 : ℝ) := by exact_mod_cast hr2_nn
              linarith [(abs_le.1 him_abs).2]
            exact ((le_div_iff₀ hDR).2 this).trans hRM
          have hq2_l : -(M : ℝ) ≤ (q2 : ℝ) := by
            have : -(Real.sqrt (X : ℝ) + (D : ℝ)) ≤ (q2 : ℝ) * (D : ℝ) := by
              have : (r2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hr2_lt.le
              linarith [(abs_le.1 him_abs).1]
            have hq_ge : -(R + 1) ≤ (q2 : ℝ) := by
              have : -(R + 1) * (D : ℝ) = -(Real.sqrt (X : ℝ) + (D : ℝ)) := by
                dsimp [R]; field_simp [hDR.ne']
              nlinarith
            have hqZ : -(M : ℤ) - 1 < q2 := by exact_mod_cast (by linarith [hRM_lt] : -((M : ℝ) + 1) < (q2 : ℝ))
            exact_mod_cast (by omega : -(M : ℤ) ≤ q2)
          exact abs_le.2 ⟨hq2_l, hq2_u⟩
        refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩
        · exact_mod_cast (abs_le.1 hq1_le).1
        · exact_mod_cast (abs_le.1 hq1_le).2
        · exact_mod_cast (abs_le.1 hq2_le).1
        · exact_mod_cast (abs_le.1 hq2_le).2
      have hz_in_sq : z ∈ sqOf (q1, q2) := by
        refine Finset.mem_image.2 ⟨(r1.toNat, r2.toNat), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
          Finset.mem_range.2 (by omega)⟩, ?_⟩
        apply Zsqrtd.ext <;> simp only [Int.toNat_of_nonneg hr1_nn, Int.toNat_of_nonneg hr2_nn] <;> omega
      have hnot_int : (q1, q2) ∉ IntGrid := fun hmem => hzNot (Finset.mem_biUnion.2 ⟨(q1, q2), hmem, hz_in_sq⟩)
      have hq_lo : 4 ≤ q1 ^ 2 + q2 ^ 2 := by
        by_contra hlt; push Not at hlt
        have hq1_sq : q1 ^ 2 ≤ 3 := by nlinarith [sq_nonneg q2]
        have hq2_sq : q2 ^ 2 ≤ 3 := by nlinarith [sq_nonneg q1]
        have hq1_b : -1 ≤ q1 ∧ q1 ≤ 1 := by constructor <;> nlinarith
        have hq2_b : -1 ≤ q2 ∧ q2 ≤ 1 := by constructor <;> nlinarith
        have hre_b : -(D : ℤ) ≤ z.re ∧ z.re ≤ 2 * (D : ℤ) := by constructor <;> nlinarith
        have him_b : -(D : ℤ) ≤ z.im ∧ z.im ≤ 2 * (D : ℤ) := by constructor <;> nlinarith
        have hre2 : z.re ^ 2 ≤ 4 * (D : ℤ) ^ 2 := by nlinarith
        have him2 : z.im ^ 2 ≤ 4 * (D : ℤ) ^ 2 := by nlinarith
        have hgn : (gnorm z : ℤ) = z.re ^ 2 + z.im ^ 2 := gnorm_eq_int z
        have : gnorm z ≤ 8 * D ^ 2 := by exact_mod_cast (by linarith : (gnorm z : ℤ) ≤ 8 * (D : ℤ) ^ 2)
        omega
      have hq_gt : (R - 2) ^ 2 < (q1 : ℝ) ^ 2 + (q2 : ℝ) ^ 2 := by
        by_contra hle; push Not at hle
        exact hnot_int (Finset.mem_filter.2 ⟨hq_grid, hq_lo, hle⟩)
      have hnorm_q : Real.sqrt (X : ℝ) - 2 * (D : ℝ) < (D : ℝ) * Real.sqrt ((q1 : ℝ) ^ 2 + (q2 : ℝ) ^ 2) := by
        have h1 : R - 2 < Real.sqrt ((q1 : ℝ) ^ 2 + (q2 : ℝ) ^ 2) := by
          rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ R - 2)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hq_gt
        have h2 : (D : ℝ) * (R - 2) = Real.sqrt (X : ℝ) - 2 * (D : ℝ) := by
          dsimp [R]; field_simp [hDR.ne']
        nlinarith
      let z0 : GaussianInt := ⟨q1 * (D : ℤ), q2 * (D : ℤ)⟩
      have hz0_norm : ‖gToC z0‖ = (D : ℝ) * Real.sqrt ((q1 : ℝ) ^ 2 + (q2 : ℝ) ^ 2) := by
        rw [norm_gToC_eq_sqrt]
        have hgn : (gnorm z0 : ℝ) = (D : ℝ) ^ 2 * ((q1 : ℝ) ^ 2 + (q2 : ℝ) ^ 2) := by
          rw [gnorm_eq_real]; dsimp [z0]; push_cast; ring
        rw [hgn, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hDR.le]
      have hdiff_z : ‖gToC z - gToC z0‖ ≤ 2 * (D : ℝ) := by
        have hsq : ‖gToC z - gToC z0‖ ^ 2 ≤ (2 * (D : ℝ)) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, gToC_re, gToC_im, z0]
          have h1 : (z.re : ℝ) - ((q1 * (D : ℤ) : ℤ) : ℝ) = (r1 : ℝ) := by exact_mod_cast (by linarith : z.re - q1 * (D : ℤ) = r1)
          have h2 : (z.im : ℝ) - ((q2 * (D : ℤ) : ℤ) : ℝ) = (r2 : ℝ) := by exact_mod_cast (by linarith : z.im - q2 * (D : ℤ) = r2)
          rw [h1, h2]
          have hr1R : (0 : ℝ) ≤ (r1 : ℝ) ∧ (r1 : ℝ) ≤ (D : ℝ) := ⟨by exact_mod_cast hr1_nn, by exact_mod_cast hr1_lt.le⟩
          have hr2R : (0 : ℝ) ≤ (r2 : ℝ) ∧ (r2 : ℝ) ≤ (D : ℝ) := ⟨by exact_mod_cast hr2_nn, by exact_mod_cast hr2_lt.le⟩
          nlinarith
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
      have htri := norm_add_le (gToC z0 - gToC z) (gToC z)
      rw [sub_add_cancel, norm_sub_rev] at htri
      have hz_gt : Real.sqrt (X : ℝ) - 4 * (D : ℝ) < ‖gToC z‖ := by linarith
      have hsq_gt : (Real.sqrt (X : ℝ) - 4 * (D : ℝ)) ^ 2 < (gnorm z : ℝ) := by
        rw [← norm_gToC_sq z]
        exact pow_lt_pow_left₀ hz_gt (by linarith) (by norm_num : 2 ≠ 0)
      have hfl : (A_out : ℝ) ≤ (Real.sqrt (X : ℝ) - 4 * (D : ℝ)) ^ 2 := Nat.floor_le (sq_nonneg _)
      exact_mod_cast (lt_of_le_of_lt hfl hsq_gt)
  have hRem_card : ((gBallPos X \ IntPts).card : ℝ) ≤ 2500 * (D : ℝ) * Real.sqrt (X : ℝ) := by
    have h1 : ((gBallPos X \ IntPts).card : ℝ) ≤
        ((gBall (16 * D ^ 2)).card : ℝ) + (((gBall X).filter (fun z => A_out < gnorm z)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hRem_sub).trans (Finset.card_union_le _ _)
    have hball_sm : ((gBall (16 * D ^ 2)).card : ℝ) ≤ 1440 * (D : ℝ) ^ 2 := by
      have hpos : 0 < 16 * D ^ 2 := by positivity
      have hprim := card_gPrimaryBall_le_twenty hpos
      have h4 : (gBall (16 * D ^ 2)).card ≤ 1 + 4 * (gPrimaryBall (16 * D ^ 2)).card := by
        have hsub : gBall (16 * D ^ 2) ⊆ insert 0 (gBallPos (16 * D ^ 2)) := by
          intro z hz
          by_cases h0 : z = 0
          · subst h0; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (mem_gBallPos.2 ⟨h0, mem_gBall.1 hz⟩)
        have hcard_pos : (gBallPos (16 * D ^ 2)).card = 4 * (gPrimaryBall (16 * D ^ 2)).card := by
          have := sum_gBallPos_eq_sum_units_primary (16 * D ^ 2) (fun _ => (1 : ℕ))
          simp [card_gUnits] at this; exact this
        calc (gBall (16 * D ^ 2)).card ≤ (insert 0 (gBallPos (16 * D ^ 2))).card := Finset.card_le_card hsub
          _ ≤ 1 + (gBallPos (16 * D ^ 2)).card := by linarith [Finset.card_insert_le (0 : GaussianInt) (gBallPos (16 * D ^ 2))]
          _ = 1 + 4 * (gPrimaryBall (16 * D ^ 2)).card := by rw [hcard_pos]
      have h4R : ((gBall (16 * D ^ 2)).card : ℝ) ≤ 1 + 4 * ((gPrimaryBall (16 * D ^ 2)).card : ℝ) := by exact_mod_cast h4
      have hD2_ge1 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ (D : ℝ) by exact_mod_cast hDpos]
      push_cast at hprim; linarith
    have hann : (((gBall X).filter (fun z => A_out < gnorm z)).card : ℝ) ≤
        800 * (D : ℝ) * Real.sqrt (X : ℝ) := by
      have hA_le_X : A_out ≤ X := by
        have h1 : (Real.sqrt (X : ℝ) - 4 * (D : ℝ)) ^ 2 ≤ (X : ℝ) :=
          (pow_le_pow_left₀ (by linarith) (by linarith) 2).trans_eq (Real.sq_sqrt hXR.le)
        exact Nat.floor_le_of_le (by exact_mod_cast h1)
      have hc := card_gBall_annulus_le A_out X hA_le_X
      have hdiff_le : (X : ℝ) - (A_out : ℝ) ≤ 8 * (D : ℝ) * Real.sqrt (X : ℝ) + 1 := by
        have hgt : (Real.sqrt (X : ℝ) - 4 * (D : ℝ)) ^ 2 - 1 < (A_out : ℝ) := by
          linarith [Nat.lt_floor_add_one ((Real.sqrt (X : ℝ) - 4 * (D : ℝ)) ^ 2)]
        have hsq : (Real.sqrt (X : ℝ) - 4 * (D : ℝ)) ^ 2 = (X : ℝ) - 8 * (D : ℝ) * Real.sqrt (X : ℝ) + 16 * (D : ℝ) ^ 2 := by
          ring_nf; rw [Real.sq_sqrt hXR.le]; ring
        nlinarith [sq_nonneg (D : ℝ)]
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDpos
      have hXsub : 0 ≤ (X : ℝ) - (A_out : ℝ) := by linarith [show (A_out : ℝ) ≤ (X : ℝ) by exact_mod_cast hA_le_X]
      calc (((gBall X).filter (fun z => A_out < gnorm z)).card : ℝ)
          ≤ Real.pi * ((X : ℝ) - (A_out : ℝ)) + 20 * Real.sqrt (X : ℝ) + 58 := hc
        _ ≤ 4 * (8 * (D : ℝ) * Real.sqrt (X : ℝ) + 1) + 20 * Real.sqrt (X : ℝ) + 58 := by nlinarith
        _ ≤ 800 * (D : ℝ) * Real.sqrt (X : ℝ) := by nlinarith [h8D, hD_ge1]
    nlinarith [h8D, show (0 : ℝ) < (D : ℝ) by exact hDR]
  have hRem_bd : ‖∑ z ∈ gBallPos X \ IntPts, gCharEval χ z * gAngleCharM m z‖ ≤
      2500 * (D : ℝ) * Real.sqrt (X : ℝ) := by
    calc ‖∑ z ∈ gBallPos X \ IntPts, gCharEval χ z * gAngleCharM m z‖
        ≤ ∑ z ∈ gBallPos X \ IntPts, ‖gCharEval χ z * gAngleCharM m z‖ := norm_sum_le _ _
      _ ≤ ∑ _z ∈ gBallPos X \ IntPts, (1 : ℝ) := Finset.sum_le_sum fun z _ => by
            rw [norm_mul]
            exact (mul_le_mul (norm_gCharEval_le_one hd χ z) (norm_gAngleCharM_le_one m z)
              (norm_nonneg _) zero_le_one).trans (by norm_num)
      _ = ((gBallPos X \ IntPts).card : ℝ) := by simp
      _ ≤ 2500 * (D : ℝ) * Real.sqrt (X : ℝ) := hRem_card
  have h4norm : 4 * ‖gGrossenDirSumM χ m X‖ = ‖∑ z ∈ gBallPos X, gCharEval χ z * gAngleCharM m z‖ := by
    rw [← h4eq, norm_mul]; norm_num
  have htot : ‖∑ z ∈ gBallPos X, gCharEval χ z * gAngleCharM m z‖ ≤
      100 * (m.natAbs : ℝ) * (D : ℝ) * Real.sqrt (X : ℝ) + 2500 * (D : ℝ) * Real.sqrt (X : ℝ) := by
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add hInt_bd hRem_bd)
  nlinarith [show 0 ≤ (m.natAbs : ℝ) * (D : ℝ) * Real.sqrt (X : ℝ) by positivity,
    show 0 ≤ (D : ℝ) * Real.sqrt (X : ℝ) by positivity]


end AllFreqGrossenCore

end

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
