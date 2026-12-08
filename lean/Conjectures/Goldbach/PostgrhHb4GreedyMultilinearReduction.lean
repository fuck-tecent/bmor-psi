import Mathlib


namespace HB4Aux.MSB

-- Scalar estimates extracted from Conjectures.Goldbach.VinogradovPolylogMinorSaving.

-- Upstream module LinnikK3Outside.NumberTheory.EgyptianFractions.GeometricCharacterBound

namespace LinnikK3Outside
noncomputable section

open scoped BigOperators

namespace MinorScalar

/-- Geometric cancellation on the complex unit circle. -/
theorem norm_geometric_sum_le_two_div {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1)
    (N : ℕ) : ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ 2 / ‖z - 1‖ := by
  rw [geom_sum_eq hne, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num [norm_pow, hz]

/-- The elementary peak bound for a geometric kernel. -/
theorem norm_geometric_sum_le_card {z : ℂ} (hz : ‖z‖ = 1) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ (N : ℝ) := by
  calc
    ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ ∑ j ∈ Finset.range N, ‖z ^ j‖ := norm_sum_le _ _
    _ = (N : ℝ) := by simp [norm_pow, hz]

/-- The chord distance for a phase of period one. -/
theorem norm_exp_phase_sub_one (x : ℝ) :
    ‖Complex.exp (Complex.I * (2 * Real.pi * x : ℝ)) - 1‖ =
      2 * |Real.sin (Real.pi * x)| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  have heq : 2 * Real.pi * x / 2 = Real.pi * x := by ring
  rw [heq, Real.norm_eq_abs, abs_mul]
  norm_num

/-- Geometric cancellation expressed directly in terms of the phase sine. -/
theorem norm_geometric_phase_sum_le {x : ℝ} (hx : Real.sin (Real.pi * x) ≠ 0)
    (N : ℕ) :
    ‖∑ j ∈ Finset.range N, (Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))) ^ j‖ ≤
      1 / |Real.sin (Real.pi * x)| := by
  have habs : 0 < |Real.sin (Real.pi * x)| := abs_pos.2 hx
  have hne : Complex.exp (Complex.I * (2 * Real.pi * x : ℝ)) ≠ 1 := by
    intro h
    have hn := norm_exp_phase_sub_one x
    rw [h, sub_self, norm_zero] at hn
    linarith
  have hbound := norm_geometric_sum_le_two_div
    (Complex.norm_exp_I_mul_ofReal (2 * Real.pi * x)) hne N
  rw [norm_exp_phase_sub_one] at hbound
  convert hbound using 1
  field_simp

/-- Uniform lower bound for the sine away from both ends of a period. -/
theorem sin_pi_mul_lower_on_middle {δ x : ℝ} (hδ : 0 < δ)
    (hleft : δ ≤ x) (hright : x ≤ 1 - δ) :
    2 * δ ≤ Real.sin (Real.pi * x) := by
  have hx0 : 0 ≤ x := le_trans hδ.le hleft
  have hx1 : 0 ≤ 1 - x := by linarith
  by_cases hx : x ≤ 1 / 2
  · have hs := Real.mul_le_sin (x := Real.pi * x)
      (mul_nonneg Real.pi_pos.le hx0) (by nlinarith [Real.pi_pos])
    have heq : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    rw [heq] at hs
    linarith
  · have hs := Real.mul_le_sin (x := Real.pi * (1 - x))
      (mul_nonneg Real.pi_pos.le hx1)
      (by nlinarith [Real.pi_pos])
    have heq : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by field_simp
    rw [heq, show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring,
      Real.sin_pi_sub] at hs
    linarith

end MinorScalar

end

end LinnikK3Outside

-- Upstream module LinnikK3Outside.NumberTheory.EgyptianFractions.RationalPhaseSpacing

namespace LinnikK3Outside
noncomputable section
open scoped BigOperators

namespace MinorScalar.RationalPhaseSpacing

/-- A reduced rational approximation with error at most `q⁻²` separates
frequencies whose index difference has absolute value at most `q/2`.
The estimate is uniform over every possible nearest integer. -/
theorem separation_of_rational_approximation
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (h : ℤ) (hne : h ≠ 0) (hsmall : 2 * |h| ≤ (q : ℤ)) (k : ℤ) :
    1 / (2 * (q : ℝ)) ≤ |α * (h : ℝ) - k| := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hhpos : (0 : ℤ) < |h| := abs_pos.mpr hne
  have hnotdvd : ¬ (q : ℤ) ∣ h := by
    intro hd
    have hle := Int.le_of_dvd hhpos ((dvd_abs (q : ℤ) h).mpr hd)
    omega
  have hnonzero : a * h - k * (q : ℤ) ≠ 0 := by
    intro hz
    apply hnotdvd
    apply hcop.symm.dvd_of_dvd_mul_left
    refine ⟨k, ?_⟩
    linear_combination hz
  have hinteger : (1 : ℝ) ≤ |(a : ℝ) * h - (k : ℝ) * q| := by
    exact_mod_cast Int.one_le_abs hnonzero
  have hsmallR : (2 : ℝ) * |(h : ℝ)| ≤ q := by exact_mod_cast hsmall
  have herr : (q : ℝ) * |α - (a : ℝ) / q| * |(h : ℝ)| ≤ 1 / 2 := by
    have hb := (le_div_iff₀ (sq_pos_of_pos hqR)).mp happrox
    have hc := mul_le_mul_of_nonneg_left hsmallR
      (mul_nonneg hqR.le (abs_nonneg (α - (a : ℝ) / q)))
    nlinarith
  have hid : (a : ℝ) * h - (k : ℝ) * q =
      (q : ℝ) * (α * h - k) - (q : ℝ) * (α - (a : ℝ) / q) * h := by
    field_simp
    ring
  have htri : |(a : ℝ) * h - (k : ℝ) * q| ≤
      (q : ℝ) * |α * h - k| + (q : ℝ) * |α - (a : ℝ) / q| * |(h : ℝ)| := by
    rw [hid]
    calc
      _ ≤ |(q : ℝ) * (α * h - k)| + |(q : ℝ) * (α - (a : ℝ) / q) * h| :=
        abs_sub _ _
      _ = _ := by simp only [abs_mul, abs_of_pos hqR]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * q)).mpr
  nlinarith

/-- Fractional parts at two nearby distinct integer indices are separated
under the same reduced rational approximation. -/
theorem fract_separation
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (m n : ℤ) (hne : m ≠ n) (hsmall : 2 * |m - n| ≤ (q : ℤ)) :
    1 / (2 * (q : ℝ)) ≤ |Int.fract (α * m) - Int.fract (α * n)| := by
  have hs := separation_of_rational_approximation α a q hq hcop happrox
    (m - n) (sub_ne_zero.mpr hne) hsmall (⌊α * m⌋ - ⌊α * n⌋)
  simpa only [Int.fract, Int.cast_sub, mul_sub, sub_sub_sub_comm] using hs

/-- A canonical finite bin index for the phase of an integer. -/
def phaseBin (q : ℕ) (α : ℝ) (n : ℤ) : ℕ :=
  ⌊2 * (q : ℝ) * Int.fract (α * n)⌋₊

theorem phaseBin_lt (q : ℕ) (hq : 0 < q) (α : ℝ) (n : ℤ) :
    phaseBin q α n < 2 * q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  apply (Nat.floor_lt (mul_nonneg (by positivity) (Int.fract_nonneg (α * (n : ℝ))))).mpr
  push_cast
  nlinarith [Int.fract_lt_one (α * n)]

/-- Bin encoding preserves the multiplicity of indices in every short block:
no two indices have the same bin. -/
theorem phaseBin_injOn
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (A : Finset ℤ) (hspan : ∀ m ∈ A, ∀ n ∈ A, 2 * |m - n| ≤ (q : ℤ)) :
    Set.InjOn (phaseBin q α) A := by
  intro m hm n hn heq
  by_contra hne
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hs := fract_separation α a q hq hcop happrox m n hne (hspan m hm n hn)
  have hmlo := Nat.floor_le (show 0 ≤ 2 * (q : ℝ) * Int.fract (α * m) from mul_nonneg (by positivity) (Int.fract_nonneg _))
  have hnlo := Nat.floor_le (show 0 ≤ 2 * (q : ℝ) * Int.fract (α * n) from mul_nonneg (by positivity) (Int.fract_nonneg _))
  have hmhi := Nat.lt_floor_add_one (2 * (q : ℝ) * Int.fract (α * m))
  have hnhi := Nat.lt_floor_add_one (2 * (q : ℝ) * Int.fract (α * n))
  change phaseBin q α m = phaseBin q α n at heq
  change (phaseBin q α m : ℝ) ≤ _ at hmlo
  change (phaseBin q α n : ℝ) ≤ _ at hnlo
  change _ < (phaseBin q α m : ℝ) + 1 at hmhi
  change _ < (phaseBin q α n : ℝ) + 1 at hnhi
  rw [heq] at hmlo hmhi
  have hlt : |Int.fract (α * m) - Int.fract (α * n)| < 1 / (2 * (q : ℝ)) := by
    apply abs_sub_lt_iff.mpr
    constructor
    · apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * q)).mpr
      nlinarith
    · apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * q)).mpr
      nlinarith
  exact (not_lt_of_ge hs) hlt

/-- A reciprocal truncated at `Y`, with its correct value at the singular
point. The special value is needed for geometric exponential sums. -/
def truncatedInv (Y x : ℝ) : ℝ := if x = 0 then Y else min Y (1 / x)

theorem truncatedInv_nonneg {Y x : ℝ} (hY : 0 ≤ Y) (hx : 0 ≤ x) :
    0 ≤ truncatedInv Y x := by
  unfold truncatedInv
  split_ifs
  · exact hY
  · exact le_min hY (one_div_nonneg.mpr hx)

theorem truncatedInv_le_cap (Y x : ℝ) : truncatedInv Y x ≤ Y := by
  unfold truncatedInv
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- Bin majorant for the one-sided reciprocal distance. -/
def binWeight (H : ℕ) (Y : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then Y else (H : ℝ) / j

theorem binWeight_nonneg {H j : ℕ} {Y : ℝ} (hY : 0 ≤ Y) :
    0 ≤ binWeight H Y j := by
  unfold binWeight
  split_ifs
  · exact hY
  · positivity

theorem truncatedInv_fract_le_binWeight (q : ℕ) (hq : 0 < q)
    (Y α : ℝ) (n : ℤ) :
    truncatedInv Y (Int.fract (α * n)) ≤ binWeight (2 * q) Y (phaseBin q α n) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  by_cases hj : phaseBin q α n = 0
  · simpa [binWeight, hj] using truncatedInv_le_cap Y (Int.fract (α * n))
  · have hjpos : (0 : ℝ) < phaseBin q α n := by exact_mod_cast Nat.pos_of_ne_zero hj
    have hlo := Nat.floor_le (show 0 ≤ 2 * (q : ℝ) * Int.fract (α * n)
      from mul_nonneg (by positivity) (Int.fract_nonneg _))
    change (phaseBin q α n : ℝ) ≤ _ at hlo
    have hxpos : 0 < Int.fract (α * n) := by nlinarith [Int.fract_nonneg (α * (n : ℝ))]
    rw [binWeight, ite_eq_right hj, truncatedInv, ite_eq_right (ne_of_gt hxpos)]
    apply (min_le_right _ _).trans
    apply (div_le_div_iff₀ hxpos hjpos).mpr
    push_cast
    simpa using hlo

/-- Summing the bin majorants costs one singular term and a harmonic sum. -/
theorem sum_binWeight_le (H : ℕ) (hH : 0 < H) (Y : ℝ) :
    (∑ j ∈ Finset.range H, binWeight H Y j) ≤
      Y + (H : ℝ) * (1 + Real.log (H : ℝ)) := by
  have hterm (j : ℕ) : binWeight H Y j =
      (if j = 0 then Y else 0) + (H : ℝ) * (1 / (j : ℝ)) := by
    by_cases hj : j = 0
    · simp [binWeight, hj]
    · simp [binWeight, hj, div_eq_mul_inv]
  have hsum : (∑ j ∈ Finset.range H, binWeight H Y j) =
      Y + (H : ℝ) * ∑ j ∈ Finset.range H, (1 / (j : ℝ)) := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [hH]
  have hrecip : (∑ j ∈ Finset.range H, (1 / (j : ℝ))) ≤ (harmonic H : ℝ) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (H + 1), (1 / (j : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        intro j _ _
        positivity
      _ = (harmonic H : ℝ) := by
        rw [Finset.sum_range_succ']
        simp [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [hsum]
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left (hrecip.trans (harmonic_le_one_add_log H)) (Nat.cast_nonneg H)

/-- A reduced rational approximation controls the sum of truncated one-sided
reciprocal distances on every short block. No cancellation hypothesis is used. -/
theorem sum_truncatedInv_fract_le
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (A : Finset ℤ) (hspan : ∀ m ∈ A, ∀ n ∈ A, 2 * |m - n| ≤ (q : ℤ))
    (Y : ℝ) (hY : 0 ≤ Y) :
    (∑ n ∈ A, truncatedInv Y (Int.fract (α * n))) ≤
      Y + (2 * (q : ℝ)) * (1 + Real.log (2 * (q : ℝ))) := by
  classical
  have hinj := phaseBin_injOn α a q hq hcop happrox A hspan
  calc
    _ ≤ ∑ n ∈ A, binWeight (2 * q) Y (phaseBin q α n) := by
      exact Finset.sum_le_sum (fun n _ => truncatedInv_fract_le_binWeight q hq Y α n)
    _ = ∑ j ∈ A.image (phaseBin q α), binWeight (2 * q) Y j := by
      rw [Finset.sum_image]
      exact fun m hm n hn heq => hinj hm hn heq
    _ ≤ ∑ j ∈ Finset.range (2 * q), binWeight (2 * q) Y j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_range.mpr (phaseBin_lt q hq α n)
      · intro j _ _
        exact binWeight_nonneg hY
    _ ≤ _ := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using sum_binWeight_le (2 * q) (by omega) Y

/-- Distance of a real phase to the nearest integer, expressed without a
choice of nearest integer. -/
def intDistance (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

@[simp] theorem intDistance_eq_abs_sub_round (x : ℝ) :
    intDistance x = |x - round x| := (abs_sub_round_eq_min x).symm

theorem intDistance_nonneg (x : ℝ) : 0 ≤ intDistance x :=
  le_min (Int.fract_nonneg x) (sub_nonneg.mpr (Int.fract_lt_one x).le)

/-- Two one-sided reciprocal majorants control the nearest-integer one,
including integer phases where the truncation must equal `Y`. -/
theorem truncatedInv_intDistance_le {Y : ℝ} (hY : 0 ≤ Y) (x : ℝ) :
    truncatedInv Y (intDistance x) ≤
      truncatedInv Y (Int.fract x) + truncatedInv Y (Int.fract (-x)) := by
  have hsecond : truncatedInv Y (1 - Int.fract x) ≤ truncatedInv Y (Int.fract (-x)) := by
    by_cases hx : Int.fract x = 0
    · have hneg := Int.fract_neg_eq_zero.mpr hx
      rw [hneg]
      simpa [truncatedInv] using truncatedInv_le_cap Y (1 - Int.fract x)
    · rw [Int.fract_neg hx]
  unfold intDistance
  rcases le_total (Int.fract x) (1 - Int.fract x) with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (truncatedInv_nonneg hY (Int.fract_nonneg _))
  · rw [min_eq_right h]
    exact hsecond.trans (le_add_of_nonneg_left (truncatedInv_nonneg hY (Int.fract_nonneg _)))

/-- The classical truncated reciprocal-distance estimate on one short block,
with an explicit constant and correct treatment of integer phases. -/
theorem sum_truncatedInv_intDistance_le
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (A : Finset ℤ) (hspan : ∀ m ∈ A, ∀ n ∈ A, 2 * |m - n| ≤ (q : ℤ))
    (Y : ℝ) (hY : 0 ≤ Y) :
    (∑ n ∈ A, truncatedInv Y (intDistance (α * n))) ≤
      2 * Y + 4 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ))) := by
  have hnegative : |(-α) - ((-a : ℤ) : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    simpa only [Int.cast_neg, neg_div, neg_sub_neg, abs_sub_comm] using happrox
  have hp := sum_truncatedInv_fract_le α a q hq hcop happrox A hspan Y hY
  have hn := sum_truncatedInv_fract_le (-α) (-a) q hq hcop.neg_left hnegative A hspan Y hY
  have hs : (∑ n ∈ A, truncatedInv Y (intDistance (α * n))) ≤
      (∑ n ∈ A, truncatedInv Y (Int.fract (α * n))) +
        ∑ n ∈ A, truncatedInv Y (Int.fract ((-α) * n)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n _
    simpa only [neg_mul] using truncatedInv_intDistance_le hY (α * n)
  linarith

/-- Any interval of `floor(q/2)+1` consecutive integers is a short block. -/
theorem short_interval_span (q : ℕ) (L : ℤ) :
    ∀ m ∈ Finset.Ico L (L + (q / 2 : ℕ) + 1),
      ∀ n ∈ Finset.Ico L (L + (q / 2 : ℕ) + 1),
        2 * |m - n| ≤ (q : ℤ) := by
  intro m hm n hn
  have hm' := Finset.mem_Ico.mp hm
  have hn' := Finset.mem_Ico.mp hn
  have hh : 2 * (q / 2 : ℕ) ≤ q := by omega
  have hh' : (2 : ℤ) * (q / 2 : ℕ) ≤ q := by exact_mod_cast hh
  have habs : |m - n| ≤ (q / 2 : ℕ) := by
    apply abs_le.mpr
    constructor <;> omega
  omega

/-- Interval form of the short-block estimate used in Type I/II decompositions. -/
theorem sum_truncatedInv_intDistance_short_interval_le
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (L : ℤ) (Y : ℝ) (hY : 0 ≤ Y) :
    (∑ n ∈ Finset.Ico L (L + (q / 2 : ℕ) + 1), truncatedInv Y (intDistance (α * n))) ≤
      2 * Y + 4 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ))) :=
  sum_truncatedInv_intDistance_le α a q hq hcop happrox _ (short_interval_span q L) Y hY

theorem sum_int_Ico_add (f : ℤ → ℝ) (L M R : ℤ)
    (hLM : L ≤ M) (hMR : M ≤ R) :
    (∑ n ∈ Finset.Ico L M, f n) + (∑ n ∈ Finset.Ico M R, f n) =
      ∑ n ∈ Finset.Ico L R, f n := by
  have hdisj : Disjoint (Finset.Ico L M) (Finset.Ico M R) := by
    apply Finset.disjoint_left.mpr
    intro n hn hn'
    have h := Finset.mem_Ico.mp hn
    have h' := Finset.mem_Ico.mp hn'
    omega
  have hunion : Finset.Ico L M ∪ Finset.Ico M R = Finset.Ico L R := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  rw [← Finset.sum_union hdisj, hunion]

/-- Aggregate an estimate on consecutive blocks, with no periodicity premise. -/
theorem sum_int_Ico_le_blocks (f : ℤ → ℝ) (B : ℕ) (hB : 0 < B) (C : ℝ)
    (hblock : ∀ L : ℤ, (∑ n ∈ Finset.Ico L (L + B), f n) ≤ C)
    (L : ℤ) (k : ℕ) :
    (∑ n ∈ Finset.Ico L (L + (k : ℤ) * B), f n) ≤ (k : ℝ) * C := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hBz : (0 : ℤ) < B := by exact_mod_cast hB
    have hleft : L ≤ L + (k : ℤ) * B := le_add_of_nonneg_right (by positivity)
    have hright : L + (k : ℤ) * B ≤ L + (k : ℤ) * B + B := by omega
    have hend : L + ((k + 1 : ℕ) : ℤ) * B = L + (k : ℤ) * B + B := by
      push_cast
      ring
    rw [hend, ← sum_int_Ico_add f L (L + (k : ℤ) * B)
      (L + (k : ℤ) * B + B) hleft hright]
    calc
      _ ≤ (k : ℝ) * C + C := add_le_add ih (hblock (L + (k : ℤ) * B))
      _ = ((k + 1 : ℕ) : ℝ) * C := by push_cast; ring

/-- Full interval version, with the exact number of short blocks. -/
theorem sum_truncatedInv_intDistance_interval_le_blocks
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (L : ℤ) (N : ℕ) (Y : ℝ) (hY : 0 ≤ Y) :
    (∑ n ∈ Finset.Ico L (L + N), truncatedInv Y (intDistance (α * n))) ≤
      ((N / (q / 2 + 1) + 1 : ℕ) : ℝ) *
        (2 * Y + 4 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ)))) := by
  let B : ℕ := q / 2 + 1
  have hB : 0 < B := by dsimp [B]; omega
  have hcover : N ≤ (N / B + 1) * B := by
    simpa only [Nat.mul_comm] using (Nat.lt_mul_div_succ N hB).le
  have hcoverZ : (N : ℤ) ≤ ((N / B + 1 : ℕ) : ℤ) * B := by exact_mod_cast hcover
  have hs := sum_int_Ico_le_blocks
    (fun n : ℤ => truncatedInv Y (intDistance (α * n))) B hB
    (2 * Y + 4 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ))))
    (fun l => by
      simpa [B, Nat.cast_add, Nat.cast_one, add_assoc] using
        sum_truncatedInv_intDistance_short_interval_le α a q hq hcop happrox l Y hY)
    L (N / B + 1)
  apply le_trans ?_ hs
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Ico_subset_Ico le_rfl (by omega)
  · intro n _ _
    exact truncatedInv_nonneg hY (intDistance_nonneg _)

/-- Standard convenient full-interval form of the rational approximation
reciprocal-distance estimate. It applies equally to negative interval origins. -/
theorem sum_truncatedInv_intDistance_interval_le
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (L : ℤ) (N : ℕ) (Y : ℝ) (hY : 0 ≤ Y) :
    (∑ n ∈ Finset.Ico L (L + N), truncatedInv Y (intDistance (α * n))) ≤
      (2 * (N : ℝ) / q + 1) *
        (2 * Y + 4 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ)))) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hh : q ≤ 2 * (q / 2 + 1) := by omega
  have hhR : (q : ℝ) ≤ 2 * ((q / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hh
  have hdivR : ((N / (q / 2 + 1) : ℕ) : ℝ) * ((q / 2 + 1 : ℕ) : ℝ) ≤ N := by
    exact_mod_cast Nat.div_mul_le_self N (q / 2 + 1)
  have hcount : ((N / (q / 2 + 1) + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) / q + 1 := by
    push_cast
    apply add_le_add _ le_rfl
    apply (le_div_iff₀ hqR).mpr
    nlinarith [mul_le_mul_of_nonneg_left hhR (Nat.cast_nonneg (N / (q / 2 + 1)) :
      (0 : ℝ) ≤ (N / (q / 2 + 1) : ℕ))]
  have hlog : 0 ≤ Real.log (2 * (q : ℝ)) := by
    apply Real.log_nonneg
    have hqone : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  exact (sum_truncatedInv_intDistance_interval_le_blocks α a q hq hcop happrox L N Y hY).trans
    (mul_le_mul_of_nonneg_right hcount (by positivity))

end MinorScalar.RationalPhaseSpacing

end

end LinnikK3Outside

-- Upstream module LinnikK3Outside.NumberTheory.EgyptianFractions.RationalPhaseHyperbola

namespace LinnikK3Outside
noncomputable section
open scoped BigOperators

namespace MinorScalar.RationalPhaseSpacing

/-- Monotonicity in the cap, valid also at integer phases. -/
theorem truncatedInv_mono_cap {Y Z : ℝ} (hYZ : Y ≤ Z) (x : ℝ) :
    truncatedInv Y x ≤ truncatedInv Z x := by
  unfold truncatedInv
  split_ifs
  · exact hYZ
  · exact min_le_min hYZ le_rfl

/-- Positive indices in the first half-block cannot approach an integer more
closely than `1/(2q)`. This removes the artificial singular term in Type I. -/
theorem intDistance_lower_bound
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (n : ℤ) (hn : n ≠ 0) (hsmall : 2 * |n| ≤ (q : ℤ)) :
    1 / (2 * (q : ℝ)) ≤ intDistance (α * n) := by
  simpa only [intDistance_eq_abs_sub_round] using
    separation_of_rational_approximation α a q hq hcop happrox n hn hsmall (round (α * n))

/-- First-block harmonic estimate with arbitrary, even varying, caps. The
bound is independent of those caps because zero frequency is excluded. -/
theorem sum_truncatedInv_first_block_le
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (cap : ℤ → ℝ) :
    (∑ n ∈ Finset.Ico 1 ((q / 2 + 1 : ℕ) : ℤ),
      truncatedInv (cap n) (intDistance (α * n))) ≤
      8 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ))) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hhalf : (2 : ℤ) * (q / 2 : ℕ) ≤ q := by exact_mod_cast (show 2 * (q / 2) ≤ q by omega)
  have hspan : ∀ m ∈ Finset.Ico 1 ((q / 2 + 1 : ℕ) : ℤ),
      ∀ n ∈ Finset.Ico 1 ((q / 2 + 1 : ℕ) : ℤ), 2 * |m - n| ≤ (q : ℤ) := by
    intro m hm n hn
    apply short_interval_span q 0 m _ n _
    · have hh := Finset.mem_Ico.mp hm
      apply Finset.mem_Ico.mpr
      push_cast at hh ⊢
      omega
    · have hh := Finset.mem_Ico.mp hn
      apply Finset.mem_Ico.mpr
      push_cast at hh ⊢
      omega
  have hpoint : ∀ n ∈ Finset.Ico 1 ((q / 2 + 1 : ℕ) : ℤ),
      truncatedInv (cap n) (intDistance (α * n)) ≤
        truncatedInv (2 * (q : ℝ)) (intDistance (α * n)) := by
    intro n hn
    have hn' := Finset.mem_Ico.mp hn
    have hnp : 0 < n := by omega
    have hsmall : 2 * |n| ≤ (q : ℤ) := by
      rw [abs_of_pos hnp]
      push_cast at hn'
      omega
    have hd := intDistance_lower_bound α a q hq hcop happrox n (by omega) hsmall
    have hdp : 0 < intDistance (α * n) := (by positivity : (0 : ℝ) < 1 / (2 * q)).trans_le hd
    have hinv : 1 / intDistance (α * n) ≤ 2 * (q : ℝ) := by
      apply (div_le_iff₀ hdp).mpr
      have hh := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * q)).mp hd
      nlinarith
    simp only [truncatedInv, ite_eq_right (ne_of_gt hdp), min_eq_right hinv]
    exact min_le_right _ _
  have hs := sum_truncatedInv_intDistance_le α a q hq hcop happrox
    (Finset.Ico 1 ((q / 2 + 1 : ℕ) : ℤ)) hspan (2 * (q : ℝ)) (by positivity)
  have hlog : 0 ≤ Real.log (2 * (q : ℝ)) := by
    apply Real.log_nonneg
    have hqone : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  exact (Finset.sum_le_sum hpoint).trans (hs.trans (by nlinarith))

/-- On later blocks the hyperbolic cap `X/n` is bounded by the cap at the
left endpoint. This is the actual ingredient that removes an `O(X)` error. -/
theorem sum_truncatedInv_hyperbolic_block_le
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (L : ℤ) (hL : 0 < L) (X : ℝ) (hX : 0 ≤ X) :
    (∑ n ∈ Finset.Ico L (L + (q / 2 + 1 : ℕ)),
      truncatedInv (X / (n : ℝ)) (intDistance (α * n))) ≤
      2 * X / (L : ℝ) + 4 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ))) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hs := sum_truncatedInv_intDistance_short_interval_le α a q hq hcop happrox
    L (X / (L : ℝ)) (by positivity)
  have hpoint : ∀ n ∈ Finset.Ico L (L + (q / 2 + 1 : ℕ)),
      truncatedInv (X / (n : ℝ)) (intDistance (α * n)) ≤
        truncatedInv (X / (L : ℝ)) (intDistance (α * n)) := by
    intro n hn
    apply truncatedInv_mono_cap
    apply div_le_div_of_nonneg_left hX hLr
    exact_mod_cast (Finset.mem_Ico.mp hn).1
  apply (Finset.sum_le_sum hpoint).trans
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc, mul_div_assoc] using hs

/-- Prefix aggregation with hyperbolic caps. The first block has no singular
term; the remaining singular terms sum harmonically rather than linearly. -/
theorem sum_truncatedInv_hyperbolic_prefix_blocks_le
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (X : ℝ) (hX : 0 ≤ X) (k : ℕ) :
    (∑ n ∈ Finset.Ico 1 ((k : ℤ) * (q / 2 + 1 : ℕ) + (q / 2 + 1 : ℕ)),
      truncatedInv (X / (n : ℝ)) (intDistance (α * n))) ≤
      ((k : ℝ) + 2) * (4 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ)))) +
        (2 * X / ((q / 2 + 1 : ℕ) : ℝ)) * (harmonic k : ℝ) := by
  let B : ℕ := q / 2 + 1
  let C : ℝ := 4 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ)))
  change (∑ n ∈ Finset.Ico 1 ((k : ℤ) * B + B),
      truncatedInv (X / (n : ℝ)) (intDistance (α * n))) ≤
      ((k : ℝ) + 2) * C + (2 * X / (B : ℝ)) * (harmonic k : ℝ)
  have hB : 0 < B := by dsimp [B]; omega
  have hBz : (0 : ℤ) < B := by exact_mod_cast hB
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  induction k with
  | zero =>
    have hs := sum_truncatedInv_first_block_le α a q hq hcop happrox (fun n => X / (n : ℝ))
    convert hs using 1 <;> simp [B, C]
    ring
  | succ k ih =>
    have hmiddle : 0 < (k : ℤ) * B + B := by positivity
    have hleft : (1 : ℤ) ≤ (k : ℤ) * B + B := by omega
    have hright : (k : ℤ) * B + B ≤ (k : ℤ) * B + B + B := by omega
    have hend : ((k + 1 : ℕ) : ℤ) * B + B = (k : ℤ) * B + B + B := by
      push_cast
      ring
    rw [hend, ← sum_int_Ico_add _ 1 ((k : ℤ) * B + B)
      ((k : ℤ) * B + B + B) hleft hright]
    have hblock := sum_truncatedInv_hyperbolic_block_le α a q hq hcop happrox
      ((k : ℤ) * B + B) hmiddle X hX
    have hrecip : 2 * X / ((k : ℝ) * B + B) =
        (2 * X / (B : ℝ)) * (1 / ((k : ℝ) + 1)) := by
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hfactor : (k : ℝ) * B + B = (B : ℝ) * ((k : ℝ) + 1) := by ring
      rw [hfactor]
      field_simp
    have hblock' : (∑ n ∈ Finset.Ico ((k : ℤ) * B + B) ((k : ℤ) * B + B + B),
        truncatedInv (X / (n : ℝ)) (intDistance (α * n))) ≤
        (2 * X / (B : ℝ)) * (1 / ((k : ℝ) + 1)) + C := by
      change (∑ n ∈ Finset.Ico ((k : ℤ) * B + B) ((k : ℤ) * B + B + B),
          truncatedInv (X / (n : ℝ)) (intDistance (α * n))) ≤
          2 * X / (((k : ℤ) * B + B : ℤ) : ℝ) + C at hblock
      push_cast at hblock
      simpa only [hrecip] using hblock
    have hharm : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / ((k : ℝ) + 1) := by
      rw [harmonic_succ]
      push_cast
      simp only [one_div]
    apply (add_le_add ih hblock').trans
    rw [hharm]
    push_cast
    ring_nf
    exact le_rfl

/-- A uniform hyperbolic reciprocal-distance bound. This is the scalar
Type-I estimate: the potentially large cap contributes `X/q`, not `X`. -/
theorem sum_truncatedInv_hyperbolic_le
    (α : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (X : ℝ) (hX : 0 ≤ X) (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 (M : ℤ),
      truncatedInv (X / (n : ℝ)) (intDistance (α * n))) ≤
      8 * ((M : ℝ) + q) * (1 + Real.log (2 * (q : ℝ))) +
        (4 * X / (q : ℝ)) * (1 + Real.log ((M : ℝ) + 1)) := by
  let B : ℕ := q / 2 + 1
  let k : ℕ := M / B
  let C : ℝ := 4 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ)))
  have hB : 0 < B := by dsimp [B]; omega
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hcover : (M : ℤ) < (k : ℤ) * B + B := by
    exact_mod_cast (Nat.lt_div_mul_add (a := M) hB)
  have hsub : Finset.Icc 1 (M : ℤ) ⊆ Finset.Ico 1 ((k : ℤ) * B + B) := by
    intro n hn
    have hh := Finset.mem_Icc.mp hn
    exact Finset.mem_Ico.mpr ⟨hh.1, hh.2.trans_lt hcover⟩
  have hsum := sum_truncatedInv_hyperbolic_prefix_blocks_le α a q hq hcop happrox X hX k
  have hsum' : (∑ n ∈ Finset.Icc 1 (M : ℤ),
      truncatedInv (X / (n : ℝ)) (intDistance (α * n))) ≤
        ((k : ℝ) + 2) * C + (2 * X / (B : ℝ)) * (harmonic k : ℝ) := by
    apply le_trans ?_ hsum
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro n hn _
    apply truncatedInv_nonneg
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      positivity
    · exact intDistance_nonneg _
  have hqB : (q : ℝ) ≤ 2 * (B : ℝ) := by
    exact_mod_cast (show q ≤ 2 * B by dsimp [B]; omega)
  have hkB : (k : ℝ) * B ≤ M := by exact_mod_cast Nat.div_mul_le_self M B
  have hkq : (k : ℝ) * q ≤ 2 * (M : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hqB (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hlogq : 0 ≤ 1 + Real.log (2 * (q : ℝ)) := by
    have hqone : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hh := Real.log_nonneg (show 1 ≤ 2 * (q : ℝ) by linarith)
    linarith
  have hCbound : ((k : ℝ) + 2) * C ≤
      8 * ((M : ℝ) + q) * (1 + Real.log (2 * (q : ℝ))) := by
    have hh := mul_le_mul_of_nonneg_right hkq hlogq
    dsimp [C]
    nlinarith
  have hA : 2 * X / (B : ℝ) ≤ 4 * X / (q : ℝ) := by
    apply (div_le_div_iff₀ hBr hqR).mpr
    nlinarith [mul_le_mul_of_nonneg_left hqB hX]
  have hharm : (harmonic k : ℝ) ≤ 1 + Real.log ((M : ℝ) + 1) := by
    have hkle : k ≤ M + 1 := (Nat.div_le_self M B).trans (by omega)
    have hmono : (harmonic k : ℝ) ≤ (harmonic (M + 1) : ℝ) := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkle)
      intro n _ _
      positivity
    exact hmono.trans (by simpa only [Nat.cast_add, Nat.cast_one] using harmonic_le_one_add_log (M + 1))
  have hharm0 : (0 : ℝ) ≤ harmonic k := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    positivity
  exact hsum'.trans (add_le_add hCbound (mul_le_mul hA hharm hharm0 (by positivity)))

end MinorScalar.RationalPhaseSpacing

end

end LinnikK3Outside

-- Upstream module LinnikK3Outside.NumberTheory.EgyptianFractions.RealPhaseEnvelope

namespace LinnikK3Outside
noncomputable section
open scoped BigOperators

namespace MinorScalar.RealPhase

/-- Distance to the nearest integer. The tie convention of `round` does not
affect this distance. -/
def integerDistance (x : ℝ) : ℝ := |x - round x|

lemma integerDistance_nonneg (x : ℝ) : 0 ≤ integerDistance x := abs_nonneg _

lemma abs_sin_fract (x : ℝ) :
    |Real.sin (Real.pi * Int.fract x)| = |Real.sin (Real.pi * x)| := by
  have he : Real.pi * Int.fract x = Real.pi * x - (⌊x⌋ : ℝ) * Real.pi := by
    simp only [Int.fract]
    ring
  rw [he, Real.sin_sub_int_mul_pi, abs_mul, abs_zpow]
  simp

/-- Jordan's sine inequality in the nearest-integer convention used by
Diophantine approximation and minor-arc spacing. -/
theorem two_integerDistance_le_abs_sin (x : ℝ) :
    2 * integerDistance x ≤ |Real.sin (Real.pi * x)| := by
  have hd : integerDistance x = min (Int.fract x) (1 - Int.fract x) :=
    abs_sub_round_eq_min x
  by_cases hzero : integerDistance x = 0
  · simp [hzero]
  have hp : 0 < integerDistance x :=
    lt_of_le_of_ne (integerDistance_nonneg x) (Ne.symm hzero)
  have hl : integerDistance x ≤ Int.fract x := by rw [hd]; exact min_le_left _ _
  have hr : Int.fract x ≤ 1 - integerDistance x := by
    have h := min_le_right (Int.fract x) (1 - Int.fract x)
    rw [← hd] at h
    linarith
  calc
    2 * integerDistance x ≤ Real.sin (Real.pi * Int.fract x) :=
      sin_pi_mul_lower_on_middle hp hl hr
    _ ≤ |Real.sin (Real.pi * Int.fract x)| := le_abs_self _
    _ = _ := abs_sin_fract x

/-- Period-one complex phase, with the same normalization as the standard
cyclic character and the circle-method Fourier sum. -/
def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))

lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [show Complex.I * (2 * Real.pi * (x + y) : ℝ) =
      Complex.I * (2 * Real.pi * x : ℝ) + Complex.I * (2 * Real.pi * y : ℝ) by
    push_cast; ring]
  exact Complex.exp_add _ _

lemma phase_nat_mul (x : ℝ) (n : ℕ) : phase ((n : ℝ) * x) = phase x ^ n := by
  unfold phase
  rw [show Complex.I * (2 * Real.pi * ((n : ℝ) * x) : ℝ) =
      (n : ℂ) * (Complex.I * (2 * Real.pi * x : ℝ)) by push_cast; ring]
  exact Complex.exp_nat_mul _ _

/-- A capped geometric envelope with the integer frequencies accounted for
explicitly, rather than assigning an invalid reciprocal at distance zero. -/
def envelope (N : ℕ) (x : ℝ) : ℝ :=
  if integerDistance x = 0 then N else min (N : ℝ) (1 / (2 * integerDistance x))

theorem norm_sum_phase_le_envelope (x : ℝ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, phase ((n : ℝ) * x)‖ ≤ envelope N x := by
  simp_rw [phase_nat_mul]
  have hcap := norm_geometric_sum_le_card (norm_phase x) N
  by_cases hx : integerDistance x = 0
  · simpa [envelope, hx] using hcap
  simp only [envelope, ite_eq_right hx]
  refine le_min hcap ?_
  have hd : 0 < integerDistance x :=
    lt_of_le_of_ne (integerDistance_nonneg x) (Ne.symm hx)
  have hs := two_integerDistance_le_abs_sin x
  have hspos : 0 < |Real.sin (Real.pi * x)| := by linarith
  calc
    _ ≤ 1 / |Real.sin (Real.pi * x)| :=
      norm_geometric_phase_sum_le (abs_pos.mp hspos) N
    _ ≤ 1 / (2 * integerDistance x) :=
      one_div_le_one_div_of_le (by positivity) hs

/-- Translating the integer interval and adding a constant phase preserve
the norm, so the same envelope handles every interval location. -/
theorem norm_sum_shift_phase_eq (x β t : ℝ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, phase (x * (t + n) + β)‖ =
      ‖∑ n ∈ Finset.range N, phase ((n : ℝ) * x)‖ := by
  have he : ∀ n : ℕ, phase (x * (t + n) + β) =
      phase (x * t + β) * phase ((n : ℝ) * x) := by
    intro n
    rw [← phase_add]
    congr 1
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, norm_mul, norm_phase, one_mul]

theorem norm_sum_shift_phase_le_envelope (x β t : ℝ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, phase (x * (t + n) + β)‖ ≤ envelope N x := by
  rw [norm_sum_shift_phase_eq]
  exact norm_sum_phase_le_envelope x N

end MinorScalar.RealPhase

end

end LinnikK3Outside

-- Upstream module LinnikK3Outside.NumberTheory.EgyptianFractions.RealTypeI

namespace LinnikK3Outside
noncomputable section
open scoped BigOperators

namespace MinorScalar.RealTypeI

open RationalPhaseSpacing

lemma geometric_envelope_le_truncated_real (t : ℝ) (M : ℕ) (cap : ℝ)
    (hM : (M : ℝ) ≤ cap) :
    RealPhase.envelope M t ≤ truncatedInv cap (intDistance t) := by
  have heq : RealPhase.integerDistance t = intDistance t := abs_sub_round_eq_min t
  unfold RealPhase.envelope
  rw [heq]
  unfold truncatedInv
  split_ifs with hzero
  · exact hM
  · have hd : 0 < intDistance t :=
      lt_of_le_of_ne (intDistance_nonneg _) (Ne.symm hzero)
    exact min_le_min hM (one_div_le_one_div_of_le hd (by linarith))

/-- The explicit scalar cost of a hyperbolic Type I sum. -/
def hyperbolicCost (X : ℝ) (M q : ℕ) : ℝ :=
  8 * ((M : ℝ) + q) * (1 + Real.log (2 * (q : ℝ))) +
    (4 * X / (q : ℝ)) * (1 + Real.log ((M : ℝ) + 1))

end MinorScalar.RealTypeI

end

end LinnikK3Outside

end HB4Aux.MSB

namespace HB4Aux.HB
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction.vonMangoldt
noncomputable section
/-- The Möbius function restricted to the initial divisor range. -/
def shortMoebius (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then (μ n : ℝ) else 0, by simp⟩

def remainder (U : ℕ) : ArithmeticFunction ℝ :=
  1 - shortMoebius U * (ζ : ArithmeticFunction ℝ)

theorem remainder_apply_eq_zero {U n : ℕ} (hn : n ≤ U) :
    remainder U n = 0 := by
  have heq : (shortMoebius U * (ζ : ArithmeticFunction ℝ)) n =
      ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) n := by
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.coe_mul_zeta_apply]
    apply Finset.sum_congr rfl
    intro d hd
    have hdU := (Nat.divisor_le hd).trans hn
    simp [shortMoebius, hdU, ArithmeticFunction.intCoe_apply]
  simp [remainder, heq, ArithmeticFunction.coe_moebius_mul_coe_zeta]

private theorem convolution_support {f g : ArithmeticFunction ℝ} {A B : ℕ}
    (hf : ∀ n < A, f n = 0) (hg : ∀ n < B, g n = 0) {n : ℕ} (hn : n < A * B) :
    (f * g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' := Nat.mem_divisorsAntidiagonal.mp hp
  by_cases ha : p.1 < A
  · rw [hf _ ha, zero_mul]
  · have hb : p.2 < B := by
      by_contra! h
      exact (not_le_of_gt hn) (hp'.1 ▸ Nat.mul_le_mul (le_of_not_gt ha) h)
    rw [hg _ hb, mul_zero]

theorem remainder_pow_support (U j : ℕ) :
    ∀ n < (U + 1) ^ j, (remainder U ^ j) n = 0 := by
  induction j with
  | zero =>
      intro n hn
      have hn0 : n = 0 := by simpa using hn
      simp [hn0]
  | succ j ih =>
      rw [pow_succ, pow_succ]
      exact fun _ hn => convolution_support ih
        (fun _ h => remainder_apply_eq_zero (Nat.le_of_lt_succ h)) hn

/-- The four convolutions have respectively one through four truncated Möbius
slots, the same number of unrestricted slots, and one logarithm. -/
theorem vonMangoldt_expansion {U n : ℕ} (hn : n < (U + 1) ^ 4) :
    (Λ n : ℝ) =
      (4 * (shortMoebius U * ArithmeticFunction.log) -
        6 * (shortMoebius U ^ 2 * (ζ : ArithmeticFunction ℝ) * ArithmeticFunction.log) +
        4 * (shortMoebius U ^ 3 * (ζ : ArithmeticFunction ℝ) ^ 2 * ArithmeticFunction.log) -
        shortMoebius U ^ 4 * (ζ : ArithmeticFunction ℝ) ^ 3 * ArithmeticFunction.log : ArithmeticFunction ℝ) n := by
  let L : ArithmeticFunction ℝ := Λ
  let z : ArithmeticFunction ℝ := ζ
  let m := shortMoebius U
  let t := ArithmeticFunction.log
  have hL : L * z = t := ArithmeticFunction.vonMangoldt_mul_zeta
  have hzero : (remainder U ^ 4 * L) n = 0 :=
    convolution_support (remainder_pow_support U 4) (B := 1) (g := L)
      (fun i hi => by
        have h : i = 0 := by omega
        simp [h, L]) (by simpa using hn)
  have hident : L =
      4 * (m * t) - 6 * (m ^ 2 * z * t) + 4 * (m ^ 3 * z ^ 2 * t) -
        m ^ 4 * z ^ 3 * t + remainder U ^ 4 * L := by
    rw [← hL]
    change L = 4 * (m * (L * z)) - 6 * (m ^ 2 * z * (L * z)) +
        4 * (m ^ 3 * z ^ 2 * (L * z)) - m ^ 4 * z ^ 3 * (L * z) +
        (1 - m * z) ^ 4 * L
    ring
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) hident
  rw [ArithmeticFunction.add_apply, hzero, add_zero] at h
  exact h


def productFiber {r : ℕ} (N n : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 N)).filter (fun x => ∏ i, x i = n)

theorem mem_productFiber {r N n : ℕ} {x : Fin r → ℕ} :
    x ∈ productFiber N n ↔ (∀ i, 1 ≤ x i ∧ x i ≤ N) ∧ (∏ i, x i) = n := by
  simp only [productFiber, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]

/-- The coefficients of a finite convolution can be read as finite tuple sums
at any index within the sharp cutoff. -/
theorem convolution_tuple_sum {r : ℕ} (f : Fin r → ArithmeticFunction ℝ) {N n : ℕ}
    (hn : 0 < n) (hnN : n ≤ N) :
    (∏ i, f i) n = ∑ x ∈ productFiber N n, ∏ i, f i (x i) := by
  classical
  induction r generalizing n with
  | zero =>
      rw [Finset.prod_of_isEmpty, ArithmeticFunction.one_apply]
      by_cases h : n = 1
      · rw [ite_eq_left h]
        have hs : productFiber (r := 0) N n = {fun i => Fin.elim0 i} := by
          ext x
          have hx : x = (fun i => Fin.elim0 i) := by subsingleton
          simp [mem_productFiber, h, hx]
        simp [hs]
      · rw [ite_eq_right h]
        have hs : productFiber (r := 0) N n = ∅ := by
          ext x
          simp [mem_productFiber, eq_comm, h]
        simp [hs]
  | succ r ih =>
      rw [Fin.prod_univ_succ, ArithmeticFunction.mul_apply]
      calc
        _ = ∑ p ∈ n.divisorsAntidiagonal,
            ∑ y ∈ productFiber N p.2, f 0 p.1 * ∏ i : Fin r, f i.succ (y i) := by
          apply Finset.sum_congr rfl
          intro p hp
          have hp0 := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
          have hp' := (Nat.mem_divisorsAntidiagonal.mp hp).1
          have hpN : p.2 ≤ N := dvd_trans (dvd_mul_left p.2 p.1) (hp' ▸ dvd_refl _) |>
            fun h => (Nat.le_of_dvd hn h).trans hnN
          rw [ih (fun i => f i.succ) hp0 hpN, Finset.mul_sum]
        _ = _ := by
          rw [Finset.sum_sigma']
          apply Finset.sum_nbij'
            (fun p : (p : ℕ × ℕ) × (Fin r → ℕ) => Fin.cons p.1.1 p.2)
            (fun x : Fin (r + 1) → ℕ => ⟨(x 0, ∏ i : Fin r, x i.succ), Fin.tail x⟩)
          · intro p hp
            obtain ⟨hp₁, hp₂⟩ := Finset.mem_sigma.mp hp
            obtain ⟨hy, hyprod⟩ := mem_productFiber.mp hp₂
            have hprod := (Nat.mem_divisorsAntidiagonal.mp hp₁).1
            apply mem_productFiber.mpr
            refine ⟨?_, ?_⟩
            · intro i
              refine Fin.cases ?_ (fun j => ?_) i
              · have hdiv : p.1.1 ∣ n := by rw [← hprod]; exact dvd_mul_right _ _
                exact ⟨Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp₁),
                  (Nat.le_of_dvd hn hdiv).trans hnN⟩
              · exact hy j
            · rw [Fin.prod_univ_succ]
              change p.1.1 * (∏ i, p.2 i) = n
              rw [hyprod, hprod]
          · intro x hx
            obtain ⟨hslots, hprod⟩ := mem_productFiber.mp hx
            exact Finset.mem_sigma.mpr
              ⟨Nat.mem_divisorsAntidiagonal.mpr
                ⟨(Fin.prod_univ_succ x).symm.trans hprod, hn.ne'⟩,
                mem_productFiber.mpr ⟨fun i => hslots i.succ, rfl⟩⟩
          · intro p hp
            have h := (mem_productFiber.mp (Finset.mem_sigma.mp hp).2).2
            cases p with
            | mk p y =>
                cases p with
                | mk d j => simp_all
          · intro x _
            exact Fin.cons_self_tail x
          · intro p _
            rw [Fin.prod_univ_succ]
            rfl

theorem conv_pair_sum {j : ℕ} (f g : Fin j → ArithmeticFunction ℝ) {n : ℕ} (hn : 0 < n) :
    ((∏ i, f i) * (∏ i, g i)) n =
      ∑ p ∈ ((Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 n)) ×ˢ
          (Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 n))).filter
          (fun p => (∏ i, p.1 i) * (∏ i, p.2 i) = n),
        (∏ i, f i (p.1 i)) * (∏ i, g i (p.2 i)) := by
  classical
  rw [ArithmeticFunction.mul_apply]
  symm
  have hmaps : ∀ p ∈ ((Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 n)) ×ˢ
          (Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 n))).filter
          (fun p => (∏ i, p.1 i) * (∏ i, p.2 i) = n),
        (fun p : (Fin j → ℕ) × (Fin j → ℕ) => ((∏ i, p.1 i), (∏ i, p.2 i))) p ∈ n.divisorsAntidiagonal := by
    intro p hp
    have := (Finset.mem_filter.mp hp).2
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨this, hn.ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro d hd
  have hd' := (Nat.mem_divisorsAntidiagonal.mp hd).1
  have hd1pos : 0 < d.1 := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hd)
  have hd2pos : 0 < d.2 := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hd)
  have hd1 : d.1 ≤ n := Nat.le_of_dvd hn ⟨d.2, hd'.symm⟩
  have hd2 : d.2 ≤ n := Nat.le_of_dvd hn ⟨d.1, by rw [← hd']; ring⟩
  rw [convolution_tuple_sum f hd1pos hd1, convolution_tuple_sum g hd2pos hd2, Finset.sum_mul_sum,
    ← Finset.sum_product']
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
    mem_productFiber, Prod.ext_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, _⟩, e1, e2⟩
    exact ⟨⟨h1, e1⟩, ⟨h2, e2⟩⟩
  · rintro ⟨⟨h1, e1⟩, ⟨h2, e2⟩⟩
    exact ⟨⟨⟨h1, h2⟩, by rw [e1, e2, hd']⟩, e1, e2⟩

theorem hb_term (z n j₀ : ℕ) (hn : 0 < n) :
    Finset.sum ((Fintype.piFinset (fun _ : Fin (j₀ + 1) => Finset.Icc 1 z) ×ˢ Fintype.piFinset (fun _ : Fin (j₀ + 1) => Finset.Icc 1 n)).filter (fun p => (Finset.prod Finset.univ (fun i : Fin (j₀ + 1) => p.1 i)) * (Finset.prod Finset.univ (fun i : Fin (j₀ + 1) => p.2 i)) = n)) (fun p => (Finset.prod Finset.univ (fun i : Fin (j₀ + 1) => ((ArithmeticFunction.moebius (p.1 i) : ℤ) : ℝ))) * Real.log (p.2 ⟨0, Nat.zero_lt_succ j₀⟩ : ℝ))
    = (shortMoebius z ^ (j₀ + 1) * (ζ : ArithmeticFunction ℝ) ^ j₀ * ArithmeticFunction.log) n := by
  classical
  let g : Fin (j₀ + 1) → ArithmeticFunction ℝ := Fin.cons ArithmeticFunction.log (fun _ => (ζ : ArithmeticFunction ℝ))
  have hG : (∏ i, g i) = ArithmeticFunction.log * (ζ : ArithmeticFunction ℝ) ^ j₀ := by
    rw [Fin.prod_univ_succ]; simp [g]
  have hF : (∏ _i : Fin (j₀ + 1), shortMoebius z) = shortMoebius z ^ (j₀ + 1) := by simp
  have hAF : shortMoebius z ^ (j₀ + 1) * (ζ : ArithmeticFunction ℝ) ^ j₀ * ArithmeticFunction.log
      = (∏ _i : Fin (j₀ + 1), shortMoebius z) * (∏ i, g i) := by rw [hF, hG]; ring
  rw [hAF, conv_pair_sum _ _ hn]
  set P : (Fin (j₀ + 1) → ℕ) × (Fin (j₀ + 1) → ℕ) → Prop := fun p => (∏ i, p.1 i) * (∏ i, p.2 i) = n
  set S := ((Fintype.piFinset (fun _ : Fin (j₀ + 1) => Finset.Icc 1 z) ×ˢ Fintype.piFinset (fun _ : Fin (j₀ + 1) => Finset.Icc 1 n)).filter P) with hS
  have hsub : S ⊆ ((Fintype.piFinset (fun _ : Fin (j₀ + 1) => Finset.Icc 1 n)) ×ˢ
          (Fintype.piFinset (fun _ : Fin (j₀ + 1) => Finset.Icc 1 n))).filter P := by
    intro p hp
    simp only [hS, P, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨h1, h2⟩, hP⟩ := hp
    refine ⟨⟨fun i => ⟨(h1 i).1, ?_⟩, h2⟩, hP⟩
    have hdv : p.1 i ∣ n := by
      rw [← hP]; exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
    exact Nat.le_of_dvd hn hdv
  symm
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro p hp
    simp only [hS, P, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc] at hp
    obtain ⟨⟨h1, h2⟩, _⟩ := hp
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      simp [shortMoebius, (h1 i).2]
    · rw [Fin.prod_univ_succ]
      have : ∀ i : Fin j₀, g i.succ (p.2 i.succ) = 1 := by
        intro i
        have := (h2 i.succ).1
        simp [g, ArithmeticFunction.natCoe_apply]; omega
      simp only [this, Finset.prod_const_one, mul_one]
      simp [g, ArithmeticFunction.log_apply]
  · intro p hp hpS
    simp only [hS, P, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc] at hp hpS
    obtain ⟨⟨h1, h2⟩, hP⟩ := hp
    have : ∃ i, z < p.1 i := by
      by_contra hcon
      push Not at hcon
      exact hpS ⟨⟨fun i => ⟨(h1 i).1, hcon i⟩, h2⟩, hP⟩
    obtain ⟨i, hi⟩ := this
    apply mul_eq_zero_of_left
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [shortMoebius]; omega

theorem part1 : (∀ (x z n : ℕ), 1 ≤ n → n ≤ x → x ≤ z ^ 4 → ArithmeticFunction.vonMangoldt n = Finset.sum (Finset.range 4) (fun j₀ => ((-1 : ℝ) ^ j₀) * (Nat.choose 4 (j₀ + 1) : ℝ) * Finset.sum ((Fintype.piFinset (fun _ : Fin (j₀ + 1) => Finset.Icc 1 z) ×ˢ Fintype.piFinset (fun _ : Fin (j₀ + 1) => Finset.Icc 1 n)).filter (fun p => (Finset.prod Finset.univ (fun i : Fin (j₀ + 1) => p.1 i)) * (Finset.prod Finset.univ (fun i : Fin (j₀ + 1) => p.2 i)) = n)) (fun p => (Finset.prod Finset.univ (fun i : Fin (j₀ + 1) => ((ArithmeticFunction.moebius (p.1 i) : ℤ) : ℝ))) * Real.log (p.2 ⟨0, Nat.zero_lt_succ j₀⟩ : ℝ)))) := by
  classical
  intro x z n hn hnx hxz
  have hlt : n < (z + 1) ^ 4 := lt_of_le_of_lt (hnx.trans hxz) (Nat.pow_lt_pow_left (Nat.lt_succ_self z) (by norm_num))
  simp only [hb_term z n _ hn]
  rw [vonMangoldt_expansion hlt]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hc (k : ℕ) (g : ArithmeticFunction ℝ) :
      (((k : ArithmeticFunction ℝ) * g) n : ℝ) = (k : ℝ) * g n := by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul]
    induction k with
    | zero => simp
    | succ k ih => simp only [succ_nsmul, add_apply, ih]
  rw [show (4 : ArithmeticFunction ℝ) = ((4 : ℕ) : ArithmeticFunction ℝ) by rfl,
    show (6 : ArithmeticFunction ℝ) = ((6 : ℕ) : ArithmeticFunction ℝ) by rfl]
  simp only [sub_apply, add_apply, hc]
  simp [Nat.choose]
  ring
end
end HB4Aux.HB

namespace HB4Aux.P2


open HB4Aux.MSB.LinnikK3Outside
open MinorScalar.RationalPhaseSpacing MinorScalar.RealPhase MinorScalar.RealTypeI

theorem part2_inner (x q u N : ℕ) (a : ℤ) (hu : 1 ≤ u) :
    ‖Finset.sum ((Finset.Icc 1 N).filter (fun n => u * n ≤ x)) (fun n => Complex.exp (((2 * Real.pi * ((a : ℝ) * ((u * n : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I))‖
      ≤ truncatedInv ((x : ℝ) / (u : ℝ)) (intDistance (((a : ℝ) / q) * (u : ℝ))) := by
  set L := min N (x / u) with hLdef
  have hset : (Finset.Icc 1 N).filter (fun n => u * n ≤ x) = Finset.Ico 1 (L + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, hLdef]
    have := @Nat.le_div_iff_mul_le u n x (by omega)
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, ?_⟩
      have : n ≤ x / u := this.mpr (by linarith [Nat.mul_comm u n])
      omega
    · rintro ⟨h1, h2⟩
      have h4 : n ≤ x / u := by omega
      have h5 := this.mp h4
      refine ⟨⟨h1, by omega⟩, by linarith [Nat.mul_comm u n]⟩
  rw [hset, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  have hterm : ∀ k : ℕ, Complex.exp (((2 * Real.pi * ((a : ℝ) * ((u * (1 + k) : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)
      = phase (((a : ℝ) / q * (u : ℝ)) * (1 + (k : ℝ)) + 0) := by
    intro k
    unfold phase
    rw [mul_comm]
    congr 2
    push_cast
    ring
  simp_rw [hterm]
  refine (norm_sum_shift_phase_le_envelope _ 0 1 L).trans ?_
  apply geometric_envelope_le_truncated_real
  have h1 : (L : ℝ) ≤ ((x / u : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
  exact h1.trans Nat.cast_div_le

theorem part2 : (∃ C_I : ℝ, 0 < C_I ∧ ∀ (x q U N : ℕ) (a : ℤ) (α : ℕ → ℂ), 2 ≤ x → 1 ≤ q → q ≤ x → 1 ≤ U → 1 ≤ N → U * N ≤ 2 * x → Int.gcd a q = 1 → (∀ u ∈ Finset.Icc 1 U, ‖α u‖ ≤ 1) → ‖Finset.sum (Finset.Icc 1 U) (fun u => α u * Finset.sum ((Finset.Icc 1 N).filter (fun n => u * n ≤ x)) (fun n => Complex.exp (((2 * Real.pi * ((a : ℝ) * ((u * n : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)))‖ ≤ C_I * ((U : ℝ) + (q : ℝ) + (x : ℝ) / (q : ℝ)) * Real.log (2 * (x : ℝ))) := by
  classical
  refine ⟨16, by norm_num, ?_⟩
  intro x q U N a α hx hq hqx hU hN hUN hgcd hα
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have step1 : ‖Finset.sum (Finset.Icc 1 U) (fun u => α u * Finset.sum ((Finset.Icc 1 N).filter (fun n => u * n ≤ x)) (fun n => Complex.exp (((2 * Real.pi * ((a : ℝ) * ((u * n : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)))‖
      ≤ ∑ u ∈ Finset.Icc 1 U, truncatedInv ((x : ℝ) / (u : ℝ)) (intDistance (((a : ℝ) / q) * (u : ℝ))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro u hu
    rw [norm_mul]
    have h1 := hα u hu
    have h2 := part2_inner x q u N a (Finset.mem_Icc.mp hu).1
    have h3 := norm_nonneg (Finset.sum ((Finset.Icc 1 N).filter (fun n => u * n ≤ x)) (fun n => Complex.exp (((2 * Real.pi * ((a : ℝ) * ((u * n : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)))
    nlinarith [norm_nonneg (α u)]
  have step2 : ∑ u ∈ Finset.Icc 1 U, truncatedInv ((x : ℝ) / (u : ℝ)) (intDistance (((a : ℝ) / q) * (u : ℝ)))
      = ∑ n ∈ Finset.Icc 1 (U : ℤ), truncatedInv ((x : ℝ) / (n : ℝ)) (intDistance (((a : ℝ) / q) * (n : ℝ))) := by
    apply Finset.sum_nbij' (fun u : ℕ => (u : ℤ)) (fun n : ℤ => n.toNat)
    · intro u hu; simp only [Finset.mem_coe, Finset.mem_Icc] at hu ⊢; omega
    · intro n hn; simp only [Finset.mem_coe, Finset.mem_Icc] at hn ⊢; omega
    · intro u _; simp
    · intro n hn; simp only [Finset.mem_coe, Finset.mem_Icc] at hn; omega
    · intro u _; push_cast; rfl
  have hcop : IsCoprime a (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  have step3 := sum_truncatedInv_hyperbolic_le ((a : ℝ) / q) a q hq hcop (by simp) (x : ℝ) (by positivity) U
  -- logarithm bookkeeping
  set l := Real.log (2 * (x : ℝ)) with hl
  have hl1 : 1 ≤ l := by
    rw [hl, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have hlq : Real.log (2 * (q : ℝ)) ≤ l := by
    rw [hl]; apply Real.log_le_log (by positivity)
    have : (q : ℝ) ≤ x := by exact_mod_cast hqx
    linarith
  have hUx : (U : ℝ) ≤ 2 * x := by
    have : U ≤ 2 * x := le_trans (Nat.le_mul_of_pos_right U hN) hUN
    exact_mod_cast this
  have hlU : Real.log ((U : ℝ) + 1) ≤ 2 * l := by
    rw [hl, ← Real.log_rpow (by positivity), Real.rpow_two]
    apply Real.log_le_log (by positivity)
    nlinarith
  have hxq : 0 ≤ (x : ℝ) / q := by positivity
  have hfinal : 8 * ((U : ℝ) + q) * (1 + Real.log (2 * (q : ℝ))) +
        (4 * (x : ℝ) / (q : ℝ)) * (1 + Real.log ((U : ℝ) + 1)) ≤ 16 * ((U : ℝ) + (q : ℝ) + (x : ℝ) / (q : ℝ)) * l := by
    have hUq : 0 ≤ (U : ℝ) + q := by positivity
    have e1 : 8 * ((U : ℝ) + q) * (1 + Real.log (2 * (q : ℝ))) ≤ 8 * ((U : ℝ) + q) * (2 * l) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have e2 : (4 * (x : ℝ) / (q : ℝ)) * (1 + Real.log ((U : ℝ) + 1)) ≤ (4 * ((x : ℝ) / q)) * (3 * l) := by
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    nlinarith
  calc _ ≤ _ := step1
    _ = _ := step2
    _ ≤ _ := step3
    _ ≤ _ := hfinal

end HB4Aux.P2

namespace HB4Aux.R3

open Finset

/-- The multilinear hypothesis antecedent of part 3 is false. -/
theorem multilinear_hyp_false :
  ¬ (∃ (δ₀ η₀ C₀ : ℝ) (q₀ : ℕ), 0 < δ₀ ∧ 0 < η₀ ∧ 0 < C₀ ∧ ∀ (q : ℕ) [NeZero q] (a : ℤ) (k : ℕ) (U : Fin k → ℕ) (α : Fin k → ℕ → ℂ), q₀ ≤ q → Int.gcd a q = 1 → (k = 3 ∨ k = 4) → (∀ j : Fin k, 1 ≤ U j) → (∀ j : Fin k, (U j : ℝ) ≤ (q : ℝ) ^ ((96 : ℝ) / 100)) → Finset.prod Finset.univ (fun j : Fin k => (U j : ℝ)) ≤ (q : ℝ) ^ ((21 : ℝ) / 10) → (∀ (j : Fin k) (u : ℕ), u ∈ Finset.Icc 1 (U j) → ‖α j u‖ ≤ (q : ℝ) ^ η₀) → (∀ (j : Fin k) (χ : DirichletCharacter ℂ q), χ ≠ 1 → ‖Finset.sum (Finset.Icc 1 (U j)) (fun u => α j u * χ (u : ZMod q))‖ ≤ (q : ℝ) ^ η₀ * Real.sqrt (U j : ℝ)) → ‖Finset.sum (Fintype.piFinset (fun j : Fin k => Finset.Icc 1 (U j))) (fun u => (Finset.prod Finset.univ (fun j : Fin k => α j (u j))) * Complex.exp (((2 * Real.pi * ((a : ℝ) * (Finset.prod Finset.univ (fun j : Fin k => (u j : ℝ))) / (q : ℝ)) : ℝ) : ℂ) * Complex.I))‖ ≤ C₀ * Real.sqrt (Finset.prod Finset.univ (fun j : Fin k => (U j : ℝ))) * (q : ℝ) ^ ((1 : ℝ) / 2 - δ₀)) := by
  classical
  rintro ⟨δ₀, η₀, C₀, q₀, hδ, hη, hC, H⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ, max (q₀ : ℝ) ((48 * C₀ + 1) ^ (1 / δ₀)) < L := exists_nat_gt _
  have hbase : (1 : ℝ) ≤ (48 * C₀ + 1) ^ (1 / δ₀) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hLR : (1 : ℝ) < L := lt_of_le_of_lt hbase (lt_of_le_of_lt (le_max_right _ _) hL)
  have hL1 : 1 ≤ L := by exact_mod_cast hLR.le
  set M : ℕ := 2 * L with hM
  set q : ℕ := 8 * M ^ 3 with hq
  have hqpos : 0 < q := by positivity
  have : NeZero q := ⟨hqpos.ne'⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqpos
  have hMR : (M : ℝ) = 2 * L := by simp [hM]
  have hqM : (q : ℝ) = 8 * (M : ℝ) ^ 3 := by simp [hq]
  -- the weights: indicator of even numbers
  let w : ℕ → ℝ := fun u => if 2 ∣ u then 1 else 0
  let α : Fin 3 → ℕ → ℂ := fun _ u => ((w u : ℝ) : ℂ)
  have hq0 : q₀ ≤ q := by
    have h1 : (q₀ : ℝ) < L := lt_of_le_of_lt (le_max_left _ _) hL
    have h2 : (q₀ : ℕ) < L := by exact_mod_cast h1
    have h3 : L ≤ q := by
      simp only [hq, hM]
      calc L ≤ 2 * L := by omega
        _ ≤ (2 * L) ^ 3 := Nat.le_self_pow (by norm_num) _
        _ ≤ 8 * (2 * L) ^ 3 := by omega
    omega
  have hgcd : Int.gcd (1 : ℤ) q = 1 := by simp
  have hU1 : ∀ j : Fin 3, 1 ≤ (fun _ : Fin 3 => M) j := fun _ => by simp [hM]; omega
  -- M ≤ q^{1/3} ≤ q^{0.96}
  have hMq : (M : ℝ) ^ 3 ≤ q := by rw [hqM]; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) M) 3]
  have hU2 : ∀ j : Fin 3, ((fun _ : Fin 3 => M) j : ℝ) ≤ (q : ℝ) ^ ((96 : ℝ) / 100) := by
    intro j
    have h1 : (M : ℝ) ≤ (q : ℝ) ^ ((3 : ℝ)⁻¹) := by
      rw [Real.le_rpow_inv_iff_of_pos (by positivity) hqR.le (by norm_num)]
      simpa [Real.rpow_natCast] using (by exact_mod_cast hMq : ((M : ℝ) ^ (3 : ℕ)) ≤ q)
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num))
  have hU3 : Finset.prod Finset.univ (fun j : Fin 3 => (((fun _ : Fin 3 => M) j : ℕ) : ℝ)) ≤ (q : ℝ) ^ ((21 : ℝ) / 10) := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc (M : ℝ) ^ 3 ≤ q := hMq
      _ = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
  have hqη : (1 : ℝ) ≤ (q : ℝ) ^ η₀ := Real.one_le_rpow hq1 hη.le
  have hα : ∀ (j : Fin 3) (u : ℕ), u ∈ Finset.Icc 1 ((fun _ : Fin 3 => M) j) → ‖α j u‖ ≤ (q : ℝ) ^ η₀ := by
    intro j u _
    refine le_trans ?_ hqη
    simp only [α, w]; split_ifs <;> simp
  have h2q : 2 ∣ q := ⟨4 * M ^ 3, by simp [hq]; ring⟩
  have hχ : ∀ (j : Fin 3) (χ : DirichletCharacter ℂ q), χ ≠ 1 → ‖Finset.sum (Finset.Icc 1 ((fun _ : Fin 3 => M) j)) (fun u => α j u * χ (u : ZMod q))‖ ≤ (q : ℝ) ^ η₀ * Real.sqrt (((fun _ : Fin 3 => M) j : ℕ) : ℝ) := by
    intro j χ _
    have hz : Finset.sum (Finset.Icc 1 M) (fun u => α j u * χ (u : ZMod q)) = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      by_cases h2 : 2 ∣ u
      · have hnu : ¬ IsUnit (u : ZMod q) := by
          rw [ZMod.isUnit_iff_coprime]
          exact Nat.not_coprime_of_dvd_of_dvd (by norm_num) h2 h2q
        simp [MulChar.map_nonunit χ hnu]
      · simp [α, w, h2]
    simp only [hz, norm_zero]
    positivity
  have key := H q 1 3 (fun _ => M) α hq0 hgcd (Or.inl rfl) hU1 hU2 hU3 hα hχ
  -- lower bound on the sum
  set S := Finset.sum (Fintype.piFinset (fun j : Fin 3 => Finset.Icc 1 ((fun _ : Fin 3 => M) j))) (fun u => (Finset.prod Finset.univ (fun j : Fin 3 => α j (u j))) * Complex.exp (((2 * Real.pi * (((1 : ℤ) : ℝ) * (Finset.prod Finset.univ (fun j : Fin 3 => (u j : ℝ))) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)) with hS
  have hcount : (∑ u ∈ Finset.Icc 1 M, w u) = L := by
    simp only [w]
    rw [Finset.sum_boole]
    have : Finset.Icc 1 M = Finset.Ioc 0 M := by ext x; simp; omega
    rw [this, Nat.Ioc_filter_dvd_card_eq_div]
    simp [hM]
  have hlow : (L : ℝ) ^ 3 / 2 ≤ S.re := by
    rw [hS, Complex.re_sum]
    have hterm : ∀ u ∈ Fintype.piFinset (fun j : Fin 3 => Finset.Icc 1 ((fun _ : Fin 3 => M) j)),
        (∏ j : Fin 3, w (u j)) / 2 ≤ ((Finset.prod Finset.univ (fun j : Fin 3 => α j (u j))) * Complex.exp (((2 * Real.pi * (((1 : ℤ) : ℝ) * (Finset.prod Finset.univ (fun j : Fin 3 => (u j : ℝ))) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)).re := by
      intro u hu
      have hprod : (Finset.prod Finset.univ (fun j : Fin 3 => α j (u j))) = (((∏ j : Fin 3, w (u j)) : ℝ) : ℂ) := by
        simp [α, Complex.ofReal_prod]
      rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      have hwnn : 0 ≤ ∏ j : Fin 3, w (u j) := Finset.prod_nonneg (fun j _ => by simp only [w]; split_ifs <;> norm_num)
      have hu' : ∀ j, u j ≤ M := fun j => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu j)).2
      have hPu : (∏ j : Fin 3, (u j : ℝ)) ≤ (M : ℝ) ^ 3 := by
        rw [Fin.prod_univ_three]
        have h0 : (u 0 : ℝ) ≤ M := by exact_mod_cast hu' 0
        have h1 : (u 1 : ℝ) ≤ M := by exact_mod_cast hu' 1
        have h2 : (u 2 : ℝ) ≤ M := by exact_mod_cast hu' 2
        calc (u 0 : ℝ) * u 1 * u 2 ≤ M * M * M := by gcongr
          _ = (M : ℝ) ^ 3 := by ring
      have hPu0 : 0 ≤ (∏ j : Fin 3, (u j : ℝ)) := Finset.prod_nonneg (fun j _ => Nat.cast_nonneg _)
      set θ := 2 * Real.pi * (((1 : ℤ) : ℝ) * (∏ j : Fin 3, (u j : ℝ)) / (q : ℝ)) with hθ
      have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
      have hθ1 : θ ≤ 1 := by
        rw [hθ]
        have hM0 : (0:ℝ) < M := by rw [hMR]; linarith
        have hM3 : (0:ℝ) < (M : ℝ) ^ 3 := by positivity
        rw [Int.cast_one, one_mul, hqM]
        have hfrac : (∏ j : Fin 3, (u j : ℝ)) / (8 * (M : ℝ) ^ 3) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        nlinarith [Real.pi_lt_four, Real.pi_pos]
      have hcos : (1 : ℝ) / 2 ≤ Real.cos θ := by
        have := Real.one_sub_sq_div_two_le_cos (x := θ)
        nlinarith
      have := mul_le_mul_of_nonneg_left hcos hwnn
      linarith
    calc (L : ℝ) ^ 3 / 2 = (∑ u ∈ Fintype.piFinset (fun j : Fin 3 => Finset.Icc 1 ((fun _ : Fin 3 => M) j)), ∏ j : Fin 3, w (u j)) / 2 := by
          rw [← Finset.prod_univ_sum (fun _ : Fin 3 => Finset.Icc 1 M) (fun _ u => w u)]
          simp [hcount]
      _ = ∑ u ∈ Fintype.piFinset (fun j : Fin 3 => Finset.Icc 1 ((fun _ : Fin 3 => M) j)), (∏ j : Fin 3, w (u j)) / 2 := by
          rw [Finset.sum_div]
      _ ≤ _ := Finset.sum_le_sum hterm
  -- upper bound on the RHS
  have hqδ : (48 * C₀ + 1) ≤ (q : ℝ) ^ δ₀ := by
    have h1 : ((48 * C₀ + 1) ^ (1 / δ₀)) ≤ (L : ℝ) := (le_max_right _ _).trans hL.le
    have h2 : (L : ℝ) ≤ q := by
      rw [hqM, hMR]
      have hL0 : (1 : ℝ) ≤ L := hLR.le
      have : (L : ℝ) ≤ (L : ℝ) ^ 3 := by
        calc (L : ℝ) = L ^ 1 := (pow_one _).symm
          _ ≤ L ^ 3 := pow_le_pow_right₀ hL0 (by norm_num)
      nlinarith
    have h3 : ((48 * C₀ + 1) ^ (1 / δ₀)) ^ δ₀ = 48 * C₀ + 1 := by
      rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hδ.ne', Real.rpow_one]
    calc (48 * C₀ + 1) = ((48 * C₀ + 1) ^ (1 / δ₀)) ^ δ₀ := h3.symm
      _ ≤ (q : ℝ) ^ δ₀ := Real.rpow_le_rpow (by positivity) (h1.trans h2) hδ.le
  have hRHS : C₀ * Real.sqrt (Finset.prod Finset.univ (fun j : Fin 3 => (((fun _ : Fin 3 => M) j : ℕ) : ℝ))) * (q : ℝ) ^ ((1 : ℝ) / 2 - δ₀) < (L : ℝ) ^ 3 / 2 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Real.rpow_sub hqR, ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt ((M : ℝ) ^ 3) * Real.sqrt q ≤ 24 * (L : ℝ) ^ 3 := by
      rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [hqM, hMR]; nlinarith [pow_nonneg (show (0:ℝ) ≤ L by positivity) 6]
    have hqδpos : 0 < (q : ℝ) ^ δ₀ := Real.rpow_pos_of_pos hqR _
    rw [mul_div_assoc', mul_assoc, div_lt_iff₀ hqδpos]
    have hL3 : 0 < (L : ℝ) ^ 3 := by positivity
    calc C₀ * (Real.sqrt ((M : ℝ) ^ 3) * Real.sqrt q) ≤ C₀ * (24 * (L : ℝ) ^ 3) := by gcongr
      _ < (L : ℝ) ^ 3 / 2 * (48 * C₀ + 1) := by nlinarith
      _ ≤ (L : ℝ) ^ 3 / 2 * (q : ℝ) ^ δ₀ := by gcongr
  have := (hlow.trans (Complex.re_le_norm S)).trans key
  linarith

end HB4Aux.R3

theorem Conjectures.Goldbach.PostgrhHb4GreedyMultilinearReduction : (by
  classical
  exact (∀ (x z n : ℕ), 1 ≤ n → n ≤ x → x ≤ z ^ 4 → ArithmeticFunction.vonMangoldt n = Finset.sum (Finset.range 4) (fun j₀ => ((-1 : ℝ) ^ j₀) * (Nat.choose 4 (j₀ + 1) : ℝ) * Finset.sum ((Fintype.piFinset (fun _ : Fin (j₀ + 1) => Finset.Icc 1 z) ×ˢ Fintype.piFinset (fun _ : Fin (j₀ + 1) => Finset.Icc 1 n)).filter (fun p => (Finset.prod Finset.univ (fun i : Fin (j₀ + 1) => p.1 i)) * (Finset.prod Finset.univ (fun i : Fin (j₀ + 1) => p.2 i)) = n)) (fun p => (Finset.prod Finset.univ (fun i : Fin (j₀ + 1) => ((ArithmeticFunction.moebius (p.1 i) : ℤ) : ℝ))) * Real.log (p.2 ⟨0, Nat.zero_lt_succ j₀⟩ : ℝ)))) ∧ (∃ C_I : ℝ, 0 < C_I ∧ ∀ (x q U N : ℕ) (a : ℤ) (α : ℕ → ℂ), 2 ≤ x → 1 ≤ q → q ≤ x → 1 ≤ U → 1 ≤ N → U * N ≤ 2 * x → Int.gcd a q = 1 → (∀ u ∈ Finset.Icc 1 U, ‖α u‖ ≤ 1) → ‖Finset.sum (Finset.Icc 1 U) (fun u => α u * Finset.sum ((Finset.Icc 1 N).filter (fun n => u * n ≤ x)) (fun n => Complex.exp (((2 * Real.pi * ((a : ℝ) * ((u * n : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)))‖ ≤ C_I * ((U : ℝ) + (q : ℝ) + (x : ℝ) / (q : ℝ)) * Real.log (2 * (x : ℝ))) ∧ ((∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → (∃ (δ₀ η₀ C₀ : ℝ) (q₀ : ℕ), 0 < δ₀ ∧ 0 < η₀ ∧ 0 < C₀ ∧ ∀ (q : ℕ) [NeZero q] (a : ℤ) (k : ℕ) (U : Fin k → ℕ) (α : Fin k → ℕ → ℂ), q₀ ≤ q → Int.gcd a q = 1 → (k = 3 ∨ k = 4) → (∀ j : Fin k, 1 ≤ U j) → (∀ j : Fin k, (U j : ℝ) ≤ (q : ℝ) ^ ((96 : ℝ) / 100)) → Finset.prod Finset.univ (fun j : Fin k => (U j : ℝ)) ≤ (q : ℝ) ^ ((21 : ℝ) / 10) → (∀ (j : Fin k) (u : ℕ), u ∈ Finset.Icc 1 (U j) → ‖α j u‖ ≤ (q : ℝ) ^ η₀) → (∀ (j : Fin k) (χ : DirichletCharacter ℂ q), χ ≠ 1 → ‖Finset.sum (Finset.Icc 1 (U j)) (fun u => α j u * χ (u : ZMod q))‖ ≤ (q : ℝ) ^ η₀ * Real.sqrt (U j : ℝ)) → ‖Finset.sum (Fintype.piFinset (fun j : Fin k => Finset.Icc 1 (U j))) (fun u => (Finset.prod Finset.univ (fun j : Fin k => α j (u j))) * Complex.exp (((2 * Real.pi * ((a : ℝ) * (Finset.prod Finset.univ (fun j : Fin k => (u j : ℝ))) / (q : ℝ)) : ℝ) : ℂ) * Complex.I))‖ ≤ C₀ * Real.sqrt (Finset.prod Finset.univ (fun j : Fin k => (U j : ℝ))) * (q : ℝ) ^ ((1 : ℝ) / 2 - δ₀)) → ∃ δ' C : ℝ, 0 < δ' ∧ 0 < C ∧ ∀ (x q : ℕ) (a : ℤ), 2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.sqrt (x : ℝ) → Int.gcd a q = 1 → ‖Finset.sum (Finset.Icc 1 x) (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ((a : ℝ) * (n : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)) - (((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((Nat.totient q : ℕ) : ℂ)) * (x : ℂ)‖ ≤ C * (x : ℝ) ^ ((3 : ℝ) / 4 - δ'))) := by
  refine ⟨HB4Aux.HB.part1, HB4Aux.P2.part2, ?_⟩
  intro _ h
  exact absurd h HB4Aux.R3.multilinear_hyp_false
