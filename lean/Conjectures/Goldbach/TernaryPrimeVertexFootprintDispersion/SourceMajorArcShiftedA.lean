import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.SourceGaussianSmoothing
import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.SourceTranslatedGrid
import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.SourceFourierDiscrepancy
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

/-!
# Shifted Major-Arc Splitting, `L⁴` Tail Bound, and Smoothed Main Term

For `Q = arcQ N = ⌊√(N/3)⌋` and a dynamic threshold `Q0` (`1 ≤ Q0 ≤ Q`), we split
`arcModel N Q Q (majorProfile N)` into `arcModelLow N Q0 Q` (`q ≤ Q0`) and
`arcModelHigh N Q0 Q` (`Q0 < q ≤ Q`).

On the shift range `|y| ≤ 1 / (4 * Q0 * Q)`:
1. Every arc of `arcModelLow` is separated from every other arc of `arcModel` by more than `|y|`,
   so cross terms vanish identically and `J_1(x + y) J_1(x)` is diagonal over `(q, a)`.
2. `arcModelHigh` satisfies `∫ ‖J_2‖⁴ ≤ C N³ (log 3N)³ / Q0²`, giving a `(4, 4, 2)` Hölder bound
   for `∫ J_2(x + y) J_2(x) g(x) dx`.
3. Integrating `smoothBoxHat σ a b y * ∫ J_1(x + y) J_1(x) e(-nx) dx` over `|y| ≤ η1` recovers
   `exp(-n / N) * (∫_0^n smoothBox σ a b v dv) * singularSeriesS n` up to an explicit power-saving error.
-/

namespace KcFirstPrimePlace

open scoped BigOperators Convolution FourierTransform
open MeasureTheory Complex Real Filter Topology Set Finset ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle KcDeviation AddCircle

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### Part 1: Splitting `arcModel` into low (`q ≤ Q0`) and high (`Q0 < q ≤ Q`) moduli -/

/-- Low-modulus major-arc model (`1 ≤ q ≤ Q0`) with arc widths `Q / (q * N)`. -/
def arcModelLow (N : ℝ) (Q0 Q : ℕ) (x : AddCircle (1 : ℝ)) : ℂ :=
  arcModel N (Q : ℝ) Q0 (majorProfile N) x

/-- High-modulus major-arc model (`Q0 < q ≤ Q`) with arc widths `Q / (q * N)`. -/
def arcModelHigh (N : ℝ) (Q0 Q : ℕ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ i ∈ (majorArcIndices Q).filter (fun i => Q0 < i.1),
    arcTerm N (Q : ℝ) (majorProfile N) i x

lemma arcModel_split {N : ℝ} {Q0 Q : ℕ} (hQ0 : Q0 ≤ Q) (x : AddCircle (1 : ℝ)) :
    arcModel N (Q : ℝ) Q (majorProfile N) x =
      arcModelLow N Q0 Q x + arcModelHigh N Q0 Q x := by
  unfold arcModelLow arcModelHigh arcModel
  have hsub : majorArcIndices Q0 = (majorArcIndices Q).filter (fun i => ¬ Q0 < i.1) := by
    ext i
    simp only [mem_majorArcIndices, Finset.mem_filter]
    omega
  rw [hsub, add_comm]
  exact (Finset.sum_filter_add_sum_filter_not (majorArcIndices Q) (fun i => Q0 < i.1) _).symm

lemma arcModelLow_memLp {N : ℝ} (hN : 0 < N) (Q0 Q : ℕ) (p : ENNReal) :
    MemLp (arcModelLow N Q0 Q) p haarAddCircle :=
  arcModel_memLp N (Q : ℝ) Q0 (majorProfile N) (majorProfile_continuous hN) p

lemma arcModelHigh_memLp {N : ℝ} (hN : 0 < N) (Q0 Q : ℕ) (p : ENNReal) :
    MemLp (arcModelHigh N Q0 Q) p haarAddCircle :=
  memLp_finsetSum _ fun i _ =>
    arcTerm_memLp N (Q : ℝ) (majorProfile N) i (majorProfile_continuous hN i.1) p

/-! ### Part 2: Shifted disjointness on `|y| ≤ 1 / (4 * Q0 * Q)` -/

/-- If `3 * Q^2 ≤ N` and `|y| ≤ 1 / (4 * Q0 * Q)`, then a low-modulus arc `i ∈ majorArcIndices Q0`
and any arc `j ∈ majorArcIndices Q` cannot overlap after shifting by `y` unless `i = j`. -/
lemma unique_arc_shifted {N y : ℝ} {Q0 Q : ℕ} (hN : 0 < N) (hQ0 : 1 ≤ Q0) (hQ0Q : Q0 ≤ Q)
    (h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N)
    (hy : |y| ≤ 1 / (4 * (Q0 : ℝ) * (Q : ℝ)))
    {i j : ℕ × ℕ} (hi : i ∈ majorArcIndices Q0) (hj : j ∈ majorArcIndices Q)
    {s t : ℝ} (hs : |s| ≤ arcWidth N (Q : ℝ) i.1) (ht : |t| ≤ arcWidth N (Q : ℝ) j.1)
    (he : ((s + arcCenter i : ℝ) : AddCircle (1 : ℝ)) =
      ((t + y + arcCenter j : ℝ) : AddCircle (1 : ℝ))) :
    i = j := by
  rcases i with ⟨q, a⟩
  rcases j with ⟨r, b⟩
  obtain ⟨hq, hqQ0, ha, hqa⟩ := mem_majorArcIndices.mp hi
  obtain ⟨hr, hrQ, hb, hrb⟩ := mem_majorArcIndices.mp hj
  dsimp only at hq hqQ0 ha hqa hr hrQ hb hrb hs ht
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hQ0' : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0
  have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (lt_of_lt_of_le hq (hqQ0.trans hQ0Q))
  let u := (a : ℝ) / (q : ℝ)
  let v := (b : ℝ) / (r : ℝ)
  change ((s + u : ℝ) : AddCircle (1 : ℝ)) = ((t + y + v : ℝ) : AddCircle (1 : ℝ)) at he
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k • (1 : ℝ) = (s + u) - (t + y + v) := by
    rw [← AddCircle.coe_eq_zero_iff, AddCircle.coe_sub, he, sub_self]
  rw [zsmul_eq_mul, mul_one] at hk
  let D : ℤ := a * r - b * q - k * q * r
  have hD : (D : ℝ) = (t + y - s) * (q : ℝ) * (r : ℝ) := by
    have heq : u - v - (k : ℝ) = t + y - s := by linarith
    rw [← heq]
    dsimp [D, u, v]
    push_cast
    field_simp
  have hdist : |t + y - s| ≤ arcWidth N (Q : ℝ) r + arcWidth N (Q : ℝ) q + |y| := by
    have h1 : t + y - s = (t - s) + y := by ring
    rw [h1]
    calc |(t - s) + y| ≤ |t - s| + |y| := abs_add_le _ _
      _ ≤ (|t| + |s|) + |y| := by linarith [abs_sub t s]
      _ ≤ (arcWidth N (Q : ℝ) r + arcWidth N (Q : ℝ) q) + |y| := by linarith
  have hDsm : |(D : ℝ)| < 1 := by
    rw [hD, abs_mul, abs_mul, abs_of_pos hq', abs_of_pos hr']
    have hq_le : (q : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hqQ0
    have hr_le : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hrQ
    have hQ0_le : (Q0 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ0Q
    have h1 : (arcWidth N (Q : ℝ) r + arcWidth N (Q : ℝ) q) * (q : ℝ) * (r : ℝ) =
        ((Q : ℝ) * (q : ℝ) + (Q : ℝ) * (r : ℝ)) / N := by
      unfold arcWidth
      field_simp
    have h2 : ((Q : ℝ) * (q : ℝ) + (Q : ℝ) * (r : ℝ)) / N ≤ 2 / 3 := by
      rw [div_le_iff₀ hN]
      have hQq : (Q : ℝ) * (q : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
      have hQr : (Q : ℝ) * (r : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
      linarith
    have h3 : |y| * (q : ℝ) * (r : ℝ) ≤ 1 / 4 := by
      have hqr : (q : ℝ) * (r : ℝ) ≤ (Q0 : ℝ) * (Q : ℝ) :=
        mul_le_mul hq_le hr_le hr'.le hQ0'.le
      have hmul := mul_le_mul hy hqr (by positivity) (by positivity)
      have hcancel : 1 / (4 * (Q0 : ℝ) * (Q : ℝ)) * ((Q0 : ℝ) * (Q : ℝ)) = 1 / 4 := by
        field_simp [hQ0'.ne', hQ'.ne']
      linarith
    calc |t + y - s| * (q : ℝ) * (r : ℝ)
        ≤ (arcWidth N (Q : ℝ) r + arcWidth N (Q : ℝ) q + |y|) * (q : ℝ) * (r : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdist hq'.le) hr'.le
      _ = (arcWidth N (Q : ℝ) r + arcWidth N (Q : ℝ) q) * (q : ℝ) * (r : ℝ) +
          |y| * (q : ℝ) * (r : ℝ) := by ring
      _ ≤ 2 / 3 + 1 / 4 := by linarith
      _ < 1 := by norm_num
  have hiD : |D| < (1 : ℤ) := by exact_mod_cast hDsm
  have hD0 : D = 0 := by rw [abs_lt] at hiD; omega
  rw [hD0, Int.cast_zero] at hD
  have hts : t + y = s := by
    have hm := (mul_eq_zero.mp hD.symm).resolve_right hr'.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hq'.ne')
  have hu : 0 ≤ u ∧ u < 1 := ⟨by dsimp [u]; positivity, (div_lt_one hq').2 (by exact_mod_cast ha)⟩
  have hv : 0 ≤ v ∧ v < 1 := ⟨by dsimp [v]; positivity, (div_lt_one hr').2 (by exact_mod_cast hb)⟩
  have hk0 : k = 0 := by
    have hm : (-1 : ℝ) < (k : ℝ) := by linarith
    have hp : (k : ℝ) < 1 := by linarith
    have hm' : (-1 : ℤ) < k := by exact_mod_cast hm
    have hp' : k < (1 : ℤ) := by exact_mod_cast hp
    omega
  rw [hk0, Int.cast_zero] at hk
  have huv : (a : ℝ) / (q : ℝ) = (b : ℝ) / (r : ℝ) := by dsimp [u, v] at hk; linarith
  have hrat : (a : ℚ) / (q : ℚ) = (b : ℚ) / (r : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    simpa only [Rat.cast_div, Rat.cast_natCast] using huv
  obtain ⟨h1, h2⟩ := Rat.div_int_inj (a := (a : ℤ)) (b := (q : ℤ)) (c := (b : ℤ)) (d := (r : ℤ))
    (by exact_mod_cast hq) (by exact_mod_cast hr) (by simpa using hqa) (by simpa using hrb)
    (by simpa using hrat)
  exact Prod.ext (by exact_mod_cast h2) (by exact_mod_cast h1)

lemma arcTerm_shifted_mul_eq_zero {N y : ℝ} {Q0 Q : ℕ} (hN : 0 < N) (hQ0 : 1 ≤ Q0) (hQ0Q : Q0 ≤ Q)
    (h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N)
    (hy : |y| ≤ 1 / (4 * (Q0 : ℝ) * (Q : ℝ)))
    {i j : ℕ × ℕ} (hi : i ∈ majorArcIndices Q0) (hj : j ∈ majorArcIndices Q) (hne : i ≠ j)
    (x : AddCircle (1 : ℝ)) :
    arcTerm N (Q : ℝ) (majorProfile N) i (x + (y : AddCircle (1 : ℝ))) *
      arcTerm N (Q : ℝ) (majorProfile N) j x = 0 := by
  by_cases h1 : |arcCoordinate i (x + (y : AddCircle (1 : ℝ)))| ≤ arcWidth N (Q : ℝ) i.1
  · by_cases h2 : |arcCoordinate j x| ≤ arcWidth N (Q : ℝ) j.1
    · exfalso
      have heq : ((arcCoordinate i (x + (y : AddCircle (1 : ℝ))) + arcCenter i : ℝ) : AddCircle (1 : ℝ)) =
          ((arcCoordinate j x + y + arcCenter j : ℝ) : AddCircle (1 : ℝ)) := by
        rw [lift_arcCoordinate i (x + (y : AddCircle (1 : ℝ)))]
        have hlift := lift_arcCoordinate j x
        rw [show arcCoordinate j x + y + arcCenter j = (arcCoordinate j x + arcCenter j) + y by ring,
          AddCircle.coe_add, hlift]
      exact hne (unique_arc_shifted hN hQ0 hQ0Q h3Q2 hy hi hj h1 h2 heq)
    · simp [arcTerm, h2]
  · simp [arcTerm, h1]

lemma arcModelLow_mul_arcModelHigh_shifted {N y : ℝ} {Q0 Q : ℕ} (hN : 0 < N) (hQ0 : 1 ≤ Q0)
    (hQ0Q : Q0 ≤ Q) (h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N)
    (hy : |y| ≤ 1 / (4 * (Q0 : ℝ) * (Q : ℝ))) (x : AddCircle (1 : ℝ)) :
    arcModelLow N Q0 Q (x + (y : AddCircle (1 : ℝ))) * arcModelHigh N Q0 Q x = 0 := by
  unfold arcModelLow arcModelHigh arcModel
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjQ : j ∈ majorArcIndices Q := (Finset.mem_filter.mp hj).1
  have hne : i ≠ j := by
    intro heq; subst heq
    have h1 := (mem_majorArcIndices.mp hi).2.1
    have h2 := (Finset.mem_filter.mp hj).2
    omega
  exact arcTerm_shifted_mul_eq_zero hN hQ0 hQ0Q h3Q2 hy hi hjQ hne x

lemma arcModelHigh_mul_arcModelLow_shifted {N y : ℝ} {Q0 Q : ℕ} (hN : 0 < N) (hQ0 : 1 ≤ Q0)
    (hQ0Q : Q0 ≤ Q) (h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N)
    (hy : |y| ≤ 1 / (4 * (Q0 : ℝ) * (Q : ℝ))) (x : AddCircle (1 : ℝ)) :
    arcModelHigh N Q0 Q (x + (y : AddCircle (1 : ℝ))) * arcModelLow N Q0 Q x = 0 := by
  have hneg : |-y| ≤ 1 / (4 * (Q0 : ℝ) * (Q : ℝ)) := by rwa [abs_neg]
  have h := arcModelLow_mul_arcModelHigh_shifted hN hQ0 hQ0Q h3Q2 hneg (x + (y : AddCircle (1 : ℝ)))
  have hshift : x + (y : AddCircle (1 : ℝ)) + ((-y : ℝ) : AddCircle (1 : ℝ)) = x := by
    rw [add_assoc, ← AddCircle.coe_add, add_neg_cancel, AddCircle.coe_zero, add_zero]
  rw [hshift, mul_comm] at h
  exact h

lemma arcModelLow_mul_arcModelLow_shifted {N y : ℝ} {Q0 Q : ℕ} (hN : 0 < N) (hQ0 : 1 ≤ Q0)
    (hQ0Q : Q0 ≤ Q) (h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N)
    (hy : |y| ≤ 1 / (4 * (Q0 : ℝ) * (Q : ℝ))) (x : AddCircle (1 : ℝ)) :
    arcModelLow N Q0 Q (x + (y : AddCircle (1 : ℝ))) * arcModelLow N Q0 Q x =
      ∑ i ∈ majorArcIndices Q0,
        arcTerm N (Q : ℝ) (majorProfile N) i (x + (y : AddCircle (1 : ℝ))) *
          arcTerm N (Q : ℝ) (majorProfile N) i x := by
  unfold arcModelLow arcModel
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · intro j hj hne
    have hjQ : j ∈ majorArcIndices Q := by
      rw [mem_majorArcIndices] at hj ⊢
      exact ⟨hj.1, hj.2.1.trans hQ0Q, hj.2.2⟩
    exact arcTerm_shifted_mul_eq_zero hN hQ0 hQ0Q h3Q2 hy hi hjQ hne.symm x
  · intro hni; exact absurd hi hni

/-! ### Part 3: `L⁴` bound on `arcModelHigh` and `(4, 4, 2)` Hölder inequality -/

private lemma majorProfile_norm_le_N_div_phi {N : ℝ} (hN : 0 < N) {q : ℕ} (hq : 0 < q) (b : ℝ) :
    ‖majorProfile N q b‖ ≤ N / (q.totient : ℝ) := by
  unfold majorProfile
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [norm_div, norm_div, Complex.norm_natCast]
  have hden_ge : N⁻¹ ≤ ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * I‖ := by
    calc N⁻¹ = (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * I).re := by
          simp [Complex.mul_re, Complex.mul_im]
      _ ≤ |(((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * I).re| := le_abs_self _
      _ ≤ ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * I‖ := Complex.abs_re_le_norm _
  have hden_pos : 0 < ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * I‖ :=
    lt_of_lt_of_le (inv_pos.mpr hN) hden_ge
  have h1 : ‖((moebius q : ℤ) : ℂ)‖ / (q.totient : ℝ) ≤ 1 / (q.totient : ℝ) :=
    div_le_div_of_nonneg_right (norm_moebius_le q) hφ.le
  calc ‖((moebius q : ℤ) : ℂ)‖ / (q.totient : ℝ) /
        ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * I‖
      ≤ (1 / (q.totient : ℝ)) / N⁻¹ := by
        calc _ ≤ (1 / (q.totient : ℝ)) /
              ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * I‖ :=
              div_le_div_of_nonneg_right h1 hden_pos.le
          _ ≤ (1 / (q.totient : ℝ)) / N⁻¹ :=
              div_le_div_of_nonneg_left (by positivity) (inv_pos.mpr hN) hden_ge
    _ = N / (q.totient : ℝ) := by field_simp [hN.ne', hφ.ne']

private lemma majorProfile_interval_L4 {N h : ℝ} (hN : 0 < N) {q : ℕ} (hq : 0 < q) (hh : 0 ≤ h) :
    (∫ b : ℝ in -h..h, ‖majorProfile N q b‖ ^ 4) ≤
      Real.pi * N ^ 3 / (q.totient : ℝ) ^ 4 := by
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hcont4 : Continuous (fun b : ℝ => ‖majorProfile N q b‖ ^ 4) :=
    ((majorProfile_continuous hN q).norm).pow 4
  have hcont2 : Continuous (fun b : ℝ => (N / (q.totient : ℝ)) ^ 2 * ‖majorProfile N q b‖ ^ 2) :=
    continuous_const.mul (((majorProfile_continuous hN q).norm).pow 2)
  have hpt : ∀ b ∈ Set.Icc (-h) h,
      ‖majorProfile N q b‖ ^ 4 ≤ (N / (q.totient : ℝ)) ^ 2 * ‖majorProfile N q b‖ ^ 2 := by
    intro b _
    have hbd := majorProfile_norm_le_N_div_phi hN hq b
    have hsq : ‖majorProfile N q b‖ ^ 2 ≤ (N / (q.totient : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd 2
    calc ‖majorProfile N q b‖ ^ 4
        = ‖majorProfile N q b‖ ^ 2 * ‖majorProfile N q b‖ ^ 2 := by ring
      _ ≤ (N / (q.totient : ℝ)) ^ 2 * ‖majorProfile N q b‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hint := intervalIntegral.integral_mono_on (by linarith : -h ≤ h)
    (hcont4.intervalIntegrable (μ := volume) _ _) (hcont2.intervalIntegrable (μ := volume) _ _) hpt
  rw [intervalIntegral.integral_const_mul] at hint
  have henergy := majorProfile_interval_energy hN hq hh
  calc ∫ b in -h..h, ‖majorProfile N q b‖ ^ 4
      ≤ (N / (q.totient : ℝ)) ^ 2 * ∫ b in -h..h, ‖majorProfile N q b‖ ^ 2 := hint
    _ ≤ (N / (q.totient : ℝ)) ^ 2 * (Real.pi * N / (q.totient : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left henergy (sq_nonneg _)
    _ = Real.pi * N ^ 3 / (q.totient : ℝ) ^ 4 := by ring

private lemma integral_arcTerm_norm_pow4 {N P : ℝ} {i : ℕ × ℕ}
    (hN : 0 < N) (hP : 0 ≤ P) (hi : 0 < i.1) (hw : arcWidth N P i.1 < 1 / 2) :
    ∫ x, ‖arcTerm N P (majorProfile N) i x‖ ^ 4 ∂haarAddCircle =
      ∫ b in -(arcWidth N P i.1)..(arcWidth N P i.1), ‖majorProfile N i.1 b‖ ^ 4 := by
  have hw0 : 0 ≤ arcWidth N P i.1 := by unfold arcWidth; positivity
  let h := arcWidth N P i.1
  have hshift : ∫ x, ‖arcTerm N P (majorProfile N) i x‖ ^ 4 ∂haarAddCircle =
      ∫ x, ‖arcTerm N P (majorProfile N) i (x + (arcCenter i : AddCircle (1 : ℝ)))‖ ^ 4 ∂haarAddCircle :=
    (MeasureTheory.integral_add_right_eq_self (μ := haarAddCircle)
      (fun x => ‖arcTerm N P (majorProfile N) i x‖ ^ 4) (arcCenter i : AddCircle (1 : ℝ))).symm
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  rw [hshift, ← hvol, ← AddCircle.integral_preimage (T := (1 : ℝ)) (t := (-1 / 2 : ℝ))]
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring]
  have hfun : ∀ b ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      ‖arcTerm N P (majorProfile N) i ((b : AddCircle (1 : ℝ)) + (arcCenter i : AddCircle (1 : ℝ)))‖ ^ 4 =
      (Set.Icc (-h) h).indicator (fun t => ‖majorProfile N i.1 t‖ ^ 4) b := by
    intro b hb
    have hcoord : arcCoordinate i ((b : AddCircle (1 : ℝ)) + (arcCenter i : AddCircle (1 : ℝ))) = b := by
      unfold arcCoordinate
      rw [add_sub_cancel_right]
      have hmem : b ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1) := by
        rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring]
      exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq hmem)
    unfold arcTerm
    rw [hcoord]
    by_cases hbh : |b| ≤ h
    · have hmem : b ∈ Set.Icc (-h) h := abs_le.mp hbh
      rw [ite_eq_left hbh, Set.indicator_of_mem hmem]
    · have hnmem : b ∉ Set.Icc (-h) h := fun hm => hbh (abs_le.mpr hm)
      rw [ite_eq_right hbh, Set.indicator_of_notMem hnmem, norm_zero, zero_pow (by norm_num)]
  rw [setIntegral_congr_fun measurableSet_Ioc hfun,
    setIntegral_indicator measurableSet_Icc]
  have hinter : Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) ∩ Set.Icc (-h) h = Set.Icc (-h) h := by
    ext b; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · exact fun ⟨_, h2⟩ => h2
    · intro ⟨h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨h1, h2⟩⟩
  rw [hinter, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by linarith : -h ≤ h)]

private lemma sum_inv_cube_Ioc_le {Q0 Q : ℕ} (hQ0 : 1 ≤ Q0) :
    (∑ q ∈ Finset.Ioc Q0 Q, (1 : ℝ) / (q : ℝ) ^ 3) ≤ 1 / (Q0 : ℝ) ^ 2 := by
  have hQ0_pos : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0
  by_cases hle : Q ≤ Q0
  · have hemp : Finset.Ioc Q0 Q = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · push Not at hle
    have hstep : ∀ q ∈ Finset.Ioc Q0 Q,
        (1 : ℝ) / (q : ℝ) ^ 3 ≤ (1 / (Q0 : ℝ)) * (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) := by
      intro q hq
      have hq1 : Q0 < q := (Finset.mem_Ioc.mp hq).1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
      have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := Nat.cast_sub (by omega)
      rw [hcast]
      have hsub : 1 / ((q : ℝ) - 1) - 1 / (q : ℝ) = 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
        field_simp [hq_pos.ne', (show (q : ℝ) - 1 ≠ 0 by linarith)]
        ring
      have hqm1_r : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      rw [hsub, one_div_mul_one_div, one_div, one_div,
        inv_le_inv₀ (by positivity) (by positivity)]
      have hqQ0 : (Q0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1.le
      nlinarith [sq_nonneg (q : ℝ)]
    have htele : ∑ q ∈ Finset.Ioc Q0 Q, (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) =
        1 / (Q0 : ℝ) - 1 / (Q : ℝ) := by
      let e : ℕ ↪ ℕ := ⟨fun k => Q0 + k + 1, fun a b h => by dsimp at h; omega⟩
      have hIoc : Finset.Ioc Q0 Q = (Finset.range (Q - Q0)).map e := by
        ext q
        simp only [Finset.mem_Ioc, Finset.mem_map, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨q - Q0 - 1, by omega, by change Q0 + (q - Q0 - 1) + 1 = q; omega⟩
        · rintro ⟨k, hk, rfl⟩; change Q0 < Q0 + k + 1 ∧ Q0 + k + 1 ≤ Q; omega
      rw [hIoc, Finset.sum_map]
      have hcongr : ∑ k ∈ Finset.range (Q - Q0), (1 / ((e k - 1 : ℕ) : ℝ) - 1 / ((e k : ℕ) : ℝ)) =
          ∑ k ∈ Finset.range (Q - Q0), (1 / ((Q0 + k : ℕ) : ℝ) - 1 / ((Q0 + (k + 1) : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [e]; congr 3 <;> omega
      rw [hcongr]
      have hsum := Finset.sum_range_sub' (fun k => (1 : ℝ) / ((Q0 + k : ℕ) : ℝ)) (Q - Q0)
      simpa [Nat.add_sub_of_le hle.le] using hsum
    calc ∑ q ∈ Finset.Ioc Q0 Q, (1 : ℝ) / (q : ℝ) ^ 3
        ≤ ∑ q ∈ Finset.Ioc Q0 Q, (1 / (Q0 : ℝ)) * (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = (1 / (Q0 : ℝ)) * ∑ q ∈ Finset.Ioc Q0 Q, (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ = (1 / (Q0 : ℝ)) * (1 / (Q0 : ℝ) - 1 / (Q : ℝ)) := by rw [htele]
      _ ≤ (1 / (Q0 : ℝ)) * (1 / (Q0 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
          linarith
      _ = 1 / (Q0 : ℝ) ^ 2 := by ring

/-- Sharp `L⁴` energy bound on the high-modulus major-arc tail `arcModelHigh N Q0 Q`:
`∫ ‖J_2‖⁴ ≤ 32 * N³ * (log (3N))³ / Q0²`. -/
lemma arcModelHigh_L4_le {N : ℝ} {Q0 Q : ℕ} (hN : 3 ≤ N) (hQ0 : 1 ≤ Q0) (hQ0Q : Q0 ≤ Q)
    (h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N) (hQN : (Q : ℝ) ≤ N) :
    ∫ x, ‖arcModelHigh N Q0 Q x‖ ^ 4 ∂haarAddCircle ≤
      32 * N ^ 3 * (Real.log (3 * N)) ^ 3 / (Q0 : ℝ) ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < Q0) hQ0Q)
  have hsmall : 2 * (Q : ℝ) * (Q : ℝ) < N := by nlinarith
  let S := (majorArcIndices Q).filter (fun i => Q0 < i.1)
  have hpt : ∀ x : AddCircle (1 : ℝ),
      ‖arcModelHigh N Q0 Q x‖ ^ 4 = ∑ i ∈ S, ‖arcTerm N (Q : ℝ) (majorProfile N) i x‖ ^ 4 := by
    intro x
    unfold arcModelHigh
    by_cases hex : ∃ i ∈ S, |arcCoordinate i x| ≤ arcWidth N (Q : ℝ) i.1
    · obtain ⟨i₀, hi₀, hact⟩ := hex
      have hother : ∀ j ∈ S, j ≠ i₀ → arcTerm N (Q : ℝ) (majorProfile N) j x = 0 := by
        intro j hj hne
        have hj' : ¬ |arcCoordinate j x| ≤ arcWidth N (Q : ℝ) j.1 := by
          intro hja
          exact hne (unique_arc_of_equal_lifts hN0 (Nat.cast_nonneg Q) hsmall
            (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hi₀).1 hja hact
            ((lift_arcCoordinate j x).trans (lift_arcCoordinate i₀ x).symm))
        simp [arcTerm, hj']
      have hsum1 : ∑ j ∈ S, arcTerm N (Q : ℝ) (majorProfile N) j x =
          arcTerm N (Q : ℝ) (majorProfile N) i₀ x :=
        Finset.sum_eq_single i₀ hother (fun h => absurd hi₀ h)
      have hsum2 : ∑ j ∈ S, ‖arcTerm N (Q : ℝ) (majorProfile N) j x‖ ^ 4 =
          ‖arcTerm N (Q : ℝ) (majorProfile N) i₀ x‖ ^ 4 :=
        Finset.sum_eq_single i₀ (fun j hj hne => by rw [hother j hj hne, norm_zero, zero_pow (by norm_num)])
          (fun h => absurd hi₀ h)
      rw [hsum1, hsum2]
    · push Not at hex
      have hall : ∀ j ∈ S, arcTerm N (Q : ℝ) (majorProfile N) j x = 0 := fun j hj => by
        simp [arcTerm, hex j hj]
      rw [Finset.sum_eq_zero hall, norm_zero, zero_pow (by norm_num),
        Finset.sum_eq_zero fun j hj => by rw [hall j hj, norm_zero, zero_pow (by norm_num)]]
  simp_rw [hpt]
  have hint : ∀ i ∈ S, Integrable (fun x => ‖arcTerm N (Q : ℝ) (majorProfile N) i x‖ ^ 4) haarAddCircle := by
    intro i _
    have h4 := arcTerm_memLp N (Q : ℝ) (majorProfile N) i (majorProfile_continuous hN0 i.1) 4
    exact h4.integrable_norm_pow (by norm_num)
  rw [integral_finsetSum S hint]
  have hterm : ∀ i ∈ S, ∫ x, ‖arcTerm N (Q : ℝ) (majorProfile N) i x‖ ^ 4 ∂haarAddCircle ≤
      Real.pi * N ^ 3 / (i.1.totient : ℝ) ^ 4 := by
    intro i hi
    have hiQ := mem_majorArcIndices.mp (Finset.mem_filter.mp hi).1
    have hw_lt : arcWidth N (Q : ℝ) i.1 < 1 / 2 := by
      unfold arcWidth
      have hi1 : (1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hiQ.1
      rw [div_lt_iff₀ (by positivity)]
      have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < Q0) hQ0Q)
      nlinarith
    rw [integral_arcTerm_norm_pow4 hN0 (Nat.cast_nonneg Q) hiQ.1 hw_lt]
    exact majorProfile_interval_L4 hN0 hiQ.1 (by unfold arcWidth; positivity)
  have hsum_le : ∑ i ∈ S, ∫ x, ‖arcTerm N (Q : ℝ) (majorProfile N) i x‖ ^ 4 ∂haarAddCircle ≤
      ∑ i ∈ S, Real.pi * N ^ 3 / (i.1.totient : ℝ) ^ 4 := Finset.sum_le_sum hterm
  have hgroup : ∑ i ∈ S, Real.pi * N ^ 3 / (i.1.totient : ℝ) ^ 4 =
      Real.pi * N ^ 3 * ∑ q ∈ Finset.Ioc Q0 Q, (1 : ℝ) / (q.totient : ℝ) ^ 3 := by
    have hfilt : ∑ i ∈ S, Real.pi * N ^ 3 / (i.1.totient : ℝ) ^ 4 =
        ∑ i ∈ majorArcIndices Q, if Q0 < i.1 then Real.pi * N ^ 3 / (i.1.totient : ℝ) ^ 4 else 0 :=
      Finset.sum_filter _ _
    rw [hfilt, sum_arcIndices Q]
    rw [Finset.mul_sum]
    have hIcc : ∑ q ∈ Finset.Icc 1 Q,
          ∑ _a ∈ (Finset.range q).filter (fun a => a.Coprime q),
            (if Q0 < q then Real.pi * N ^ 3 / (q.totient : ℝ) ^ 4 else 0) =
        ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Q0 < q),
          Real.pi * N ^ 3 * (1 / (q.totient : ℝ) ^ 3) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q hq => ?_
      split_ifs with hqQ0
      · rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.range q).filter (fun a => a.Coprime q)).card = q.totient := by
          rw [Nat.totient_eq_card_coprime]
          refine congrArg Finset.card (Finset.filter_congr fun a _ => ?_)
          exact Nat.coprime_comm
        rw [hcard]
        have hφ_ne : (q.totient : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.totient_pos.mpr (Finset.mem_Icc.mp hq).1).ne'
        field_simp [hφ_ne]
      · simp
    rw [hIcc]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have htot_sum : ∑ q ∈ Finset.Ioc Q0 Q, (1 : ℝ) / (q.totient : ℝ) ^ 3 ≤
      8 * (Real.log (3 * N)) ^ 3 / (Q0 : ℝ) ^ 2 := by
    have hL : 0 ≤ Real.log (3 * N) := Real.log_nonneg (by linarith)
    have hpt_q : ∀ q ∈ Finset.Ioc Q0 Q,
        (1 : ℝ) / (q.totient : ℝ) ^ 3 ≤ 8 * (Real.log (3 * N)) ^ 3 * (1 / (q : ℝ) ^ 3) := by
      intro q hq
      have hq_lo : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
      have hq_hi : (q : ℝ) ≤ N := (by exact_mod_cast (Finset.mem_Ioc.mp hq).2 : (q : ℝ) ≤ (Q : ℝ)).trans hQN
      have hrat := totient_ratio_le_two_log hq_lo hN hq_hi
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_lo
      have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_lo
      have hinv : 1 / (q.totient : ℝ) ≤ (2 * Real.log (3 * N)) / (q : ℝ) := by
        rw [div_le_div_iff₀ hφ_pos hq_pos, one_mul]
        exact (div_le_iff₀ hφ_pos).mp hrat
      have hpow := pow_le_pow_left₀ (by positivity) hinv 3
      calc (1 : ℝ) / (q.totient : ℝ) ^ 3 = (1 / (q.totient : ℝ)) ^ 3 := by ring
        _ ≤ ((2 * Real.log (3 * N)) / (q : ℝ)) ^ 3 := hpow
        _ = 8 * (Real.log (3 * N)) ^ 3 * (1 / (q : ℝ) ^ 3) := by ring
    calc ∑ q ∈ Finset.Ioc Q0 Q, (1 : ℝ) / (q.totient : ℝ) ^ 3
        ≤ ∑ q ∈ Finset.Ioc Q0 Q, 8 * (Real.log (3 * N)) ^ 3 * (1 / (q : ℝ) ^ 3) :=
          Finset.sum_le_sum hpt_q
      _ = 8 * (Real.log (3 * N)) ^ 3 * ∑ q ∈ Finset.Ioc Q0 Q, (1 : ℝ) / (q : ℝ) ^ 3 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 8 * (Real.log (3 * N)) ^ 3 * (1 / (Q0 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_inv_cube_Ioc_le hQ0) (by positivity)
      _ = 8 * (Real.log (3 * N)) ^ 3 / (Q0 : ℝ) ^ 2 := by ring
  have hpi4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
  calc ∑ i ∈ S, ∫ x, ‖arcTerm N (Q : ℝ) (majorProfile N) i x‖ ^ 4 ∂haarAddCircle
      ≤ Real.pi * N ^ 3 * ∑ q ∈ Finset.Ioc Q0 Q, (1 : ℝ) / (q.totient : ℝ) ^ 3 :=
        hsum_le.trans_eq hgroup
    _ ≤ 4 * N ^ 3 * (8 * (Real.log (3 * N)) ^ 3 / (Q0 : ℝ) ^ 2) := by
        have hsum_nn : 0 ≤ ∑ q ∈ Finset.Ioc Q0 Q, (1 : ℝ) / (q.totient : ℝ) ^ 3 :=
          Finset.sum_nonneg fun _ _ => by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_right hpi4 (by positivity)) htot_sum hsum_nn (by positivity)
    _ = 32 * N ^ 3 * (Real.log (3 * N)) ^ 3 / (Q0 : ℝ) ^ 2 := by ring

/-- `(4, 4, 2)` Hölder inequality for `∫ J_2(x + y) J_2(x) g(x) dx` via two Cauchy-Schwarz steps. -/
lemma norm_integral_arcModelHigh_shifted_mul_le {N : ℝ} {Q0 Q : ℕ} (hN : 0 < N) (y : ℝ)
    {g : AddCircle (1 : ℝ) → ℂ} (hg : MemLp g 2 haarAddCircle) :
    ‖∫ x, arcModelHigh N Q0 Q (x + (y : AddCircle (1 : ℝ))) * arcModelHigh N Q0 Q x * g x
        ∂haarAddCircle‖ ≤
      Real.sqrt (∫ x, ‖arcModelHigh N Q0 Q x‖ ^ 4 ∂haarAddCircle) *
        Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂haarAddCircle) := by
  let J := arcModelHigh N Q0 Q
  let Jy := fun x : AddCircle (1 : ℝ) => J (x + (y : AddCircle (1 : ℝ)))
  have hJ4 : MemLp J 4 haarAddCircle := arcModelHigh_memLp hN Q0 Q 4
  have hJy4 : MemLp Jy 4 haarAddCircle :=
    hJ4.comp_measurePreserving (MeasureTheory.measurePreserving_add_right haarAddCircle _)
  have hJ4_int : Integrable (fun x => ‖J x‖ ^ 4) haarAddCircle :=
    hJ4.integrable_norm_pow (by norm_num)
  have hJy4_int : Integrable (fun x => ‖Jy x‖ ^ 4) haarAddCircle :=
    hJy4.integrable_norm_pow (by norm_num)
  have hJnorm2 : MemLp (fun x => ‖J x‖ ^ 2) 2 haarAddCircle :=
    (memLp_two_iff_integrable_sq (hJ4.aestronglyMeasurable.norm.pow 2)).mpr
      (hJ4_int.congr (Filter.Eventually.of_forall fun x => by dsimp only [Pi.pow_apply]; ring))
  have hJynorm2 : MemLp (fun x => ‖Jy x‖ ^ 2) 2 haarAddCircle :=
    (memLp_two_iff_integrable_sq (hJy4.aestronglyMeasurable.norm.pow 2)).mpr
      (hJy4_int.congr (Filter.Eventually.of_forall fun x => by dsimp only [Pi.pow_apply]; ring))
  have hprod2 : MemLp (fun x => ‖Jy x * J x‖) 2 haarAddCircle :=
    (memLp_two_iff_integrable_sq ((hJy4.aestronglyMeasurable.mul hJ4.aestronglyMeasurable).norm)).mpr
      ((hJynorm2.integrable_mul hJnorm2).congr (Filter.Eventually.of_forall fun x => by dsimp only [Pi.mul_apply]; rw [norm_mul, mul_pow]))
  have hcs1 : ∫ x, ‖Jy x * J x‖ * ‖g x‖ ∂haarAddCircle ≤
      Real.sqrt (∫ x, ‖Jy x * J x‖ ^ 2 ∂haarAddCircle) *
        Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂haarAddCircle) := by
    have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) hprod2 hg.norm
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h
  have hcs2 : ∫ x, ‖Jy x * J x‖ ^ 2 ∂haarAddCircle ≤
      ∫ x, ‖J x‖ ^ 4 ∂haarAddCircle := by
    have heq : (fun x => ‖Jy x * J x‖ ^ 2) = fun x => ‖Jy x‖ ^ 2 * ‖J x‖ ^ 2 := by
      ext x; rw [norm_mul, mul_pow]
    rw [heq]
    have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hJynorm2 hJnorm2
    have hshift : ∫ x, (‖Jy x‖ ^ 2) ^ 2 ∂haarAddCircle = ∫ x, (‖J x‖ ^ 2) ^ 2 ∂haarAddCircle :=
      MeasureTheory.integral_add_right_eq_self (fun x => (‖J x‖ ^ 2) ^ 2) _
    have h4eq : ∀ x, (‖J x‖ ^ 2) ^ 2 = ‖J x‖ ^ 4 := fun x => by ring
    simp_rw [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
    rw [hshift] at h
    simp_rw [h4eq] at h
    have hnn : 0 ≤ ∫ x, ‖J x‖ ^ 4 ∂haarAddCircle := integral_nonneg fun _ => by positivity
    rwa [Real.mul_self_sqrt hnn] at h
  calc ‖∫ x, Jy x * J x * g x ∂haarAddCircle‖
      ≤ ∫ x, ‖Jy x * J x * g x‖ ∂haarAddCircle := MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ x, ‖Jy x * J x‖ * ‖g x‖ ∂haarAddCircle := by simp_rw [norm_mul]
    _ ≤ Real.sqrt (∫ x, ‖Jy x * J x‖ ^ 2 ∂haarAddCircle) *
          Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂haarAddCircle) := hcs1
    _ ≤ Real.sqrt (∫ x, ‖J x‖ ^ 4 ∂haarAddCircle) *
          Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂haarAddCircle) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcs2) (Real.sqrt_nonneg _)

/-! ### Part 4: 1D archimedean integral `archOne` and its sharp approximation -/

/-- One-sided Laplace Fourier integral truncated to `[-h, h]`:
`archOne a v h = ∫_{-h}^h exp(-2πi v u) / (a - 2πi u) du`. -/
def archOne (a v h : ℝ) : ℂ :=
  ∫ u in -h..h, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ))) /
    ((a : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)

/-- Ideal limit of `archOne a v h` as `h → ∞`: `1_{v > 0} * exp(-a v)`. -/
def expRayVal (a v : ℝ) : ℂ :=
  if 0 < v then Complex.exp ((-a : ℂ) * (v : ℂ)) else 0

lemma norm_expRayVal_le_one {a : ℝ} (ha : 0 < a) (v : ℝ) : ‖expRayVal a v‖ ≤ 1 := by
  unfold expRayVal
  split_ifs with hv
  · rw [Complex.norm_exp]
    have hre : ((-a : ℂ) * (v : ℂ)).re = -(a * v) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    rw [hre]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · simp

lemma norm_archDen_sq (a u : ℝ) :
    ‖(a : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + (2 * Real.pi * u) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma archDen_ne_zero {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (a : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp [Complex.mul_re, Complex.mul_im] at hre
  exact ha.ne' hre

/-- Uniform logarithmic bound: `‖archOne a v h‖ ≤ 1 + log (1 + 2π h / a)`. -/
lemma norm_archOne_le {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (v : ℝ) :
    ‖archOne a v h‖ ≤ 1 + Real.log (1 + 2 * Real.pi * h / a) := by
  unfold archOne
  have hnorm_le : ‖∫ u in -h..h,
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ))) /
          ((a : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)‖ ≤
      ∫ u in -h..h, (Real.sqrt (a ^ 2 + (2 * Real.pi * u) ^ 2))⁻¹ := by
    calc ‖∫ u in -h..h, _‖
        ≤ ∫ u in -h..h, ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ))) /
            ((a : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ = ∫ u in -h..h, (Real.sqrt (a ^ 2 + (2 * Real.pi * u) ^ 2))⁻¹ := by
          refine intervalIntegral.integral_congr fun u _ => ?_
          rw [norm_div]
          have hnum : ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ)))‖ = 1 := by
            rw [Complex.norm_exp]
            have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ))).re = 0 := by
              have : -(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ)) =
                  ((-(2 * Real.pi * v * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [this, Complex.mul_I_re, Complex.ofReal_im]; ring
            rw [hre, Real.exp_zero]
          have hden : ‖(a : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖ =
              Real.sqrt (a ^ 2 + (2 * Real.pi * u) ^ 2) := by
            rw [← norm_archDen_sq a u, Real.sqrt_sq (norm_nonneg _)]
          rw [hnum, hden, one_div]
  -- Split `[-h, h]` into `[-h, 0]` and `[0, h]`, and use evenness
  have hcont : Continuous (fun u : ℝ => (Real.sqrt (a ^ 2 + (2 * Real.pi * u) ^ 2))⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun u => (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsplit : ∫ u in -h..h, (Real.sqrt (a ^ 2 + (2 * Real.pi * u) ^ 2))⁻¹ =
      2 * ∫ u in (0 : ℝ)..h, (Real.sqrt (a ^ 2 + (2 * Real.pi * u) ^ 2))⁻¹ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-h) 0) (hcont.intervalIntegrable 0 h)]
    have heven : ∫ u in -h..(0 : ℝ), (Real.sqrt (a ^ 2 + (2 * Real.pi * u) ^ 2))⁻¹ =
        ∫ u in (0 : ℝ)..h, (Real.sqrt (a ^ 2 + (2 * Real.pi * u) ^ 2))⁻¹ := by
      have hsub := intervalIntegral.integral_comp_neg
        (f := fun u : ℝ => (Real.sqrt (a ^ 2 + (2 * Real.pi * u) ^ 2))⁻¹) (a := (0 : ℝ)) (b := h)
      simp only [neg_zero, mul_neg, neg_sq] at hsub
      exact hsub.symm
    linarith
  -- Upper bound on `[0, h]` using `1 / √(a² + (2πu)²) ≤ 1 / (a + 2πu) * √2`!
  -- Wait: `(a + 2πu)² ≤ 2 (a² + (2πu)²)`, so `1 / √(a² + (2πu)²) ≤ √2 / (a + 2πu)`!
  -- And `∫_0^h √2 / (a + 2πu) du = (√2 / (2π)) * log(1 + 2πh/a)`!
  have hdom : ∫ u in (0 : ℝ)..h, (Real.sqrt (a ^ 2 + (2 * Real.pi * u) ^ 2))⁻¹ ≤
      (Real.sqrt 2 / (2 * Real.pi)) * Real.log (1 + 2 * Real.pi * h / a) := by
    let F : ℝ → ℝ := fun u => (Real.sqrt 2 / (2 * Real.pi)) * Real.log (a + 2 * Real.pi * u)
    let g : ℝ → ℝ := fun u => Real.sqrt 2 / (a + 2 * Real.pi * u)
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) h, HasDerivAt F (g u) u := by
      intro u hu
      rw [Set.uIcc_of_le hh.le] at hu
      have hpos : 0 < a + 2 * Real.pi * u := by
        have : 0 ≤ 2 * Real.pi * u := mul_nonneg (by positivity) hu.1
        linarith
      have h1 : HasDerivAt (fun x : ℝ => a + 2 * Real.pi * x) (2 * Real.pi) u := by
        have hlin : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) u := by
          simpa using (hasDerivAt_id u).const_mul (2 * Real.pi)
        exact hlin.const_add a
      have h2 := (h1.log hpos.ne').const_mul (Real.sqrt 2 / (2 * Real.pi))
      refine h2.congr_deriv ?_
      dsimp only [g]
      field_simp [Real.pi_ne_zero, hpos.ne']
    have hg_cont : ContinuousOn g (Set.uIcc 0 h) := by
      rw [Set.uIcc_of_le hh.le]
      have hden_c : Continuous (fun u : ℝ => a + 2 * Real.pi * u) :=
        continuous_const.add (continuous_const.mul continuous_id)
      refine continuousOn_const.div hden_c.continuousOn fun u hu => ?_
      have h0 : 0 ≤ 2 * Real.pi * u := mul_nonneg (by positivity) hu.1
      exact (show 0 < a + 2 * Real.pi * u by linarith).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hg_cont.intervalIntegrable)
    have hpt : ∀ u ∈ Set.Icc (0 : ℝ) h,
        (Real.sqrt (a ^ 2 + (2 * Real.pi * u) ^ 2))⁻¹ ≤ g u := by
      intro u hu
      dsimp only [g]
      have hpos1 : 0 < Real.sqrt (a ^ 2 + (2 * Real.pi * u) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hpos2 : 0 < a + 2 * Real.pi * u := by
        have : 0 ≤ 2 * Real.pi * u := mul_nonneg (by positivity) hu.1
        linarith
      rw [inv_eq_one_div, div_le_div_iff₀ hpos1 hpos2, one_mul]
      have hsq : (a + 2 * Real.pi * u) ^ 2 ≤
          (Real.sqrt 2 * Real.sqrt (a ^ 2 + (2 * Real.pi * u) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg (a - 2 * Real.pi * u)]
      have hrhs_nn : 0 ≤ Real.sqrt 2 * Real.sqrt (a ^ 2 + (2 * Real.pi * u) ^ 2) := by positivity
      exact (sq_le_sq₀ hpos2.le hrhs_nn).mp hsq
    have hmono := intervalIntegral.integral_mono_on hh.le
      (hcont.intervalIntegrable (μ := volume) 0 h) hg_cont.intervalIntegrable hpt
    have hval : F h - F 0 = (Real.sqrt 2 / (2 * Real.pi)) * Real.log (1 + 2 * Real.pi * h / a) := by
      dsimp only [F]
      rw [mul_zero, add_zero, ← mul_sub, ← Real.log_div (by positivity) ha.ne']
      congr 2
      field_simp [ha.ne']
    linarith
  have hc_le : 2 * (Real.sqrt 2 / (2 * Real.pi)) ≤ 1 := by
    rw [show 2 * (Real.sqrt 2 / (2 * Real.pi)) = Real.sqrt 2 / Real.pi by field_simp [Real.pi_ne_zero]]
    rw [div_le_one Real.pi_pos]
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      calc Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := by norm_num
    linarith [Real.pi_gt_three]
  have hlog_nn : 0 ≤ Real.log (1 + 2 * Real.pi * h / a) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  calc ‖archOne a v h‖
      ≤ 2 * ∫ u in (0 : ℝ)..h, (Real.sqrt (a ^ 2 + (2 * Real.pi * u) ^ 2))⁻¹ := by
        rw [← hsplit]; exact hnorm_le
    _ ≤ 2 * ((Real.sqrt 2 / (2 * Real.pi)) * Real.log (1 + 2 * Real.pi * h / a)) := by linarith
    _ = (2 * (Real.sqrt 2 / (2 * Real.pi))) * Real.log (1 + 2 * Real.pi * h / a) := by ring
    _ ≤ 1 * Real.log (1 + 2 * Real.pi * h / a) := mul_le_mul_of_nonneg_right hc_le hlog_nn
    _ ≤ 1 + Real.log (1 + 2 * Real.pi * h / a) := by linarith

/-- Full-line integral of `exp(-2πi v u) / (a - 2πi u)^2` for `v < 0` is `0`. -/
private lemma archimedean_integral_neg {a v : ℝ} (ha : 0 < a) (hv : v < 0) :
    ∫ u : ℝ, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ))) /
      ((a : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I) ^ 2 = 0 := by
  let eRay : ℝ → ℂ := Set.indicator (Set.Ioi (0 : ℝ)) (fun t : ℝ => Complex.exp ((-a : ℂ) * (t : ℂ)))
  have heRay_int : Integrable eRay := by
    have h1 : IntegrableOn (fun t : ℝ => Complex.exp ((-a : ℂ) * (t : ℂ))) (Set.Ioi (0 : ℝ)) := by
      have hre : ((-a : ℂ)).re < 0 := by rw [← Complex.ofReal_neg, Complex.ofReal_re]; linarith
      exact integrableOn_exp_mul_complex_Ioi hre 0
    exact (integrable_indicator_iff measurableSet_Ioi).mpr h1
  let conv : ℝ → ℂ := eRay ⋆[ContinuousLinearMap.mul ℂ ℂ] eRay
  have hconv_int : Integrable conv := heRay_int.integrable_convolution _ heRay_int
  have hconv_zero : ∀ y : ℝ, y < 0 → conv y = 0 := by
    intro y hy
    change ∫ t : ℝ, eRay t * eRay (y - t) = 0
    have h0 : ∀ t : ℝ, eRay t * eRay (y - t) = 0 := by
      intro t
      by_cases ht : 0 < t
      · have hyt : y - t ∉ Set.Ioi (0 : ℝ) := by simp [Set.mem_Ioi]; linarith
        simp [eRay, Set.indicator_of_notMem hyt]
      · have ht' : t ∉ Set.Ioi (0 : ℝ) := by simp [Set.mem_Ioi]; linarith
        simp [eRay, Set.indicator_of_notMem ht']
    simp_rw [h0, integral_zero]
  have hconv_cont : ContinuousAt conv v := by
    have hev : conv =ᶠ[𝓝 v] fun _ => (0 : ℂ) := (gt_mem_nhds hv).mono fun y hy => hconv_zero y hy
    exact continuousAt_const.congr_of_eventuallyEq hev
  have hf_eRay : ∀ b : ℝ, 𝓕 eRay b = 1 / ((a : ℂ) + 2 * (Real.pi : ℂ) * (b : ℂ) * Complex.I) := by
    intro b
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hfun : (fun t : ℝ => Complex.exp (-(2 * (Real.pi : ℂ) * (t : ℂ) * (b : ℂ) * Complex.I)) • eRay t) =
        (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ => Complex.exp ((-((a : ℂ) + 2 * (Real.pi : ℂ) * (b : ℂ) * Complex.I)) * (t : ℂ))) := by
      ext t
      by_cases ht : t ∈ Set.Ioi (0 : ℝ)
      · simp only [eRay, Set.indicator_of_mem ht, smul_eq_mul, ← Complex.exp_add]
        congr 1; ring
      · simp [eRay, Set.indicator_of_notMem ht]
    have hrew : (fun t : ℝ => Complex.exp ((↑(-2 * Real.pi * t * b) : ℂ) * Complex.I) • eRay t) =
        (fun t : ℝ => Complex.exp (-(2 * (Real.pi : ℂ) * (t : ℂ) * (b : ℂ) * Complex.I)) • eRay t) := by
      ext t; congr 2; push_cast; ring
    rw [hrew, hfun, integral_indicator measurableSet_Ioi]
    have hre : (-((a : ℂ) + 2 * (Real.pi : ℂ) * (b : ℂ) * Complex.I)).re < 0 := by
      simp [Complex.mul_re, Complex.mul_im]; linarith
    rw [integral_exp_mul_complex_Ioi hre 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  have hf_conv : ∀ b : ℝ, 𝓕 conv b = 1 / ((a : ℂ) + 2 * (Real.pi : ℂ) * (b : ℂ) * Complex.I) ^ 2 := by
    intro b
    rw [show conv = eRay ⋆[ContinuousLinearMap.mul ℂ ℂ] eRay from rfl,
      Real.fourier_mul_convolution_eq heRay_int heRay_int, hf_eRay b, one_div, one_div, ← mul_inv, sq]
  have hf_int : Integrable (𝓕 conv) := by
    have heq : 𝓕 conv = fun b : ℝ => 1 / ((a : ℂ) + 2 * (Real.pi : ℂ) * (b : ℂ) * Complex.I) ^ 2 :=
      funext hf_conv
    rw [heq]
    let m := min (a ^ 2) 1
    have hm : 0 < m := lt_min (sq_pos_of_pos ha) zero_lt_one
    have hmeas_f : AEStronglyMeasurable (fun b : ℝ => 1 / ((a : ℂ) + 2 * (Real.pi : ℂ) * (b : ℂ) * Complex.I) ^ 2) volume :=
      (continuous_const.div ((continuous_const.add ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).pow 2)
        (fun b => pow_ne_zero 2 (by intro h0; have := congr_arg Complex.re h0; simp [Complex.mul_re, Complex.mul_im] at this; linarith))).aestronglyMeasurable
    refine ((integrable_inv_one_add_sq).const_mul m⁻¹).mono' hmeas_f
      (Filter.Eventually.of_forall fun b => ?_)
    rw [norm_div, norm_one, norm_pow, one_div]
    have hnsq : ‖(a : ℂ) + 2 * (Real.pi : ℂ) * (b : ℂ) * Complex.I‖ ^ 2 =
        a ^ 2 + (2 * Real.pi * b) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.mul_re, Complex.mul_im]; ring
    rw [hnsq, ← mul_inv_rev]
    apply inv_anti₀ (by positivity)
    have h1 : m ≤ a ^ 2 := min_le_left _ _
    have h2 : m ≤ (2 * Real.pi) ^ 2 := (min_le_right _ _).trans (by nlinarith [Real.pi_gt_three])
    nlinarith [sq_nonneg b]
  have hinv := hconv_int.fourier_fourierInv_eq hf_int hconv_cont
  rw [hconv_zero v hv, Real.fourier_real_eq_integral_exp_smul] at hinv
  have hEq : ∫ u : ℝ, Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ))) /
        ((a : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I) ^ 2 =
      ∫ u : ℝ, Complex.exp ((↑(-2 * Real.pi * u * v) : ℂ) * Complex.I) • 𝓕⁻ conv u := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [Real.fourierInv_eq_fourier_neg, hf_conv (-u), smul_eq_mul, mul_one_div]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [hEq, hinv]

/-- Sharp 1-step IBP approximation of `archOne a v h` for all `v ≠ 0`:
`‖archOne a v h - expRayVal a v‖ ≤ 1 / (π² * |v| * h)`. -/
lemma norm_archOne_sub_expRayVal_le {a h v : ℝ} (ha : 0 < a) (hh : 0 < h) (hv : v ≠ 0) :
    ‖archOne a v h - expRayVal a v‖ ≤ 1 / (Real.pi ^ 2 * |v| * h) := by
  -- Step 1: 1-step IBP on `[-h, h]`
  let H : ℝ → ℂ := fun u =>
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ))) /
      ((-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))) *
        ((a : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I))
  let f1 : ℝ → ℂ := fun u =>
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ))) /
      ((a : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)
  let f2 : ℝ → ℂ := fun u =>
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ))) /
      ((a : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I) ^ 2
  have hvc : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2piv : -(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) ≠ 0 := by
    simp [hpic, Complex.I_ne_zero, hvc]
  have hderiv : ∀ u : ℝ, HasDerivAt H (f1 u - ((v : ℂ)⁻¹) * f2 u) u := by
    intro u
    have hnum : HasDerivAt
        (fun x : ℝ => Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (x : ℂ))))
        ((-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))) *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ)))) u := by
      have hlin : HasDerivAt (fun x : ℝ => -(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (x : ℂ)))
          (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))) u := by
        have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
        have := hid.const_mul (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)))
        refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
          |>.congr_deriv (by ring)
      simpa [mul_comm] using hlin.cexp
    have hden : HasDerivAt
        (fun x : ℝ => (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))) *
          ((a : ℂ) - 2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I))
        ((-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))) * (-(2 * (Real.pi : ℂ) * Complex.I))) u := by
      have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      have hlin : HasDerivAt (fun x : ℝ => (a : ℂ) - 2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I)
          (-(2 * (Real.pi : ℂ) * Complex.I)) u := by
        have h1 := ((hid.const_mul (2 * (Real.pi : ℂ))).mul_const Complex.I).const_sub (a : ℂ)
        refine h1.congr_deriv (by ring)
      exact hlin.const_mul _
    have hden_ne : (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))) *
        ((a : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero h2piv (archDen_ne_zero ha u)
    have hq := hnum.div hden hden_ne
    refine hq.congr_deriv ?_
    dsimp only [f1, f2]
    have hdu := archDen_ne_zero ha u
    field_simp [hvc, hpic, Complex.I_ne_zero, hdu]
  have hnum_cont : Continuous (fun u : ℝ =>
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ)))) :=
    Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
  have hden_cont : Continuous (fun u : ℝ =>
      (a : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I) :=
    continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hf1_cont : Continuous f1 := hnum_cont.div hden_cont (archDen_ne_zero ha)
  have hf2_cont : Continuous f2 :=
    hnum_cont.div (hden_cont.pow 2) fun u => pow_ne_zero 2 (archDen_ne_zero ha u)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    ((hf1_cont.sub (continuous_const.mul hf2_cont)).intervalIntegrable (-h) h)
  have hsub := intervalIntegral.integral_sub (a := -h) (b := h) (μ := volume)
    (f := f1) (g := fun y => (v : ℂ)⁻¹ * f2 y)
    (hf1_cont.intervalIntegrable (-h) h)
    (((continuous_const (y := (v : ℂ)⁻¹)).mul hf2_cont).intervalIntegrable (-h) h)
  rw [hsub, intervalIntegral.integral_const_mul] at hftc
  have hibp : archOne a v h = (H h - H (-h)) + (v : ℂ)⁻¹ * ∫ u in -h..h, f2 u := by
    change ∫ u in -h..h, f1 u = _; linear_combination hftc
  -- Step 2: Full-line integral of `f2` equals `v * expRayVal a v`
  have hfull : ∫ u : ℝ, f2 u = (v : ℂ) * expRayVal a v := by
    unfold expRayVal
    rcases lt_trichotomy 0 v with hvpos | rfl | hvneg
    · rw [ite_eq_left hvpos]
      have h := archimedean_integral ha hvpos
      rw [← h]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only [f2]; congr 2; push_cast; ring
    · exact absurd rfl hv
    · rw [ite_eq_right (not_lt.mpr hvneg.le), mul_zero]
      exact archimedean_integral_neg ha hvneg
  -- Step 3: Bound `‖H h - H (-h)‖ ≤ 1 / (2π² |v| h)`
  have hH_bd : ∀ u : ℝ, |u| = h → ‖H u‖ ≤ 1 / (4 * Real.pi ^ 2 * |v| * h) := by
    intro u hu
    dsimp only [H]
    rw [norm_div, norm_mul]
    have hnum : ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ))).re = 0 := by
        have : -(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ)) =
            ((-(2 * Real.pi * v * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.mul_I_re, Complex.ofReal_im]; ring
      rw [hre, Real.exp_zero]
    have hd1 : ‖-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))‖ = 2 * Real.pi * |v| := by
      rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, mul_one]
    have hd2 : 2 * Real.pi * h ≤ ‖(a : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖ := by
      have hsq : (2 * Real.pi * h) ^ 2 ≤ ‖(a : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖ ^ 2 := by
        rw [norm_archDen_sq, ← hu, mul_pow, sq_abs, ← mul_pow]
        nlinarith [sq_nonneg a]
      nlinarith [norm_nonneg ((a : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)]
    rw [hnum, hd1]
    have hv_pos : 0 < |v| := abs_pos.mpr hv
    calc 1 / (2 * Real.pi * |v| * ‖(a : ℂ) - 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I‖)
        ≤ 1 / (2 * Real.pi * |v| * (2 * Real.pi * h)) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hd2 (by positivity))
      _ = 1 / (4 * Real.pi ^ 2 * |v| * h) := by ring
  have hbdry : ‖H h - H (-h)‖ ≤ 1 / (2 * Real.pi ^ 2 * |v| * h) := by
    calc ‖H h - H (-h)‖ ≤ ‖H h‖ + ‖H (-h)‖ := norm_sub_le _ _
      _ ≤ 1 / (4 * Real.pi ^ 2 * |v| * h) + 1 / (4 * Real.pi ^ 2 * |v| * h) :=
          by exact add_le_add (hH_bd h (abs_of_pos hh)) (hH_bd (-h) (by rw [abs_neg, abs_of_pos hh]))
      _ = 1 / (2 * Real.pi ^ 2 * |v| * h) := by ring
  -- Step 4: Bound tail `‖(∫_{-h}^h f2) - (∫_ℝ f2)‖ ≤ 1 / (2π² h)`
  have hf2_int : Integrable f2 := by
    let m := min (a ^ 2) 1
    have hm : 0 < m := lt_min (sq_pos_of_pos ha) zero_lt_one
    refine ((integrable_inv_one_add_sq).const_mul m⁻¹).mono' hf2_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    dsimp only [f2]
    rw [norm_div, norm_pow, norm_archDen_sq]
    have hnum : ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ))).re = 0 := by
        have : -(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ)) =
            ((-(2 * Real.pi * v * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.mul_I_re, Complex.ofReal_im]; ring
      rw [hre, Real.exp_zero]
    rw [hnum, one_div, ← mul_inv_rev]
    apply inv_anti₀ (by positivity)
    have h1 : m ≤ a ^ 2 := min_le_left _ _
    have h2 : m ≤ (2 * Real.pi) ^ 2 := (min_le_right _ _).trans (by nlinarith [Real.pi_gt_three])
    nlinarith [sq_nonneg u]
  have htail_Ioi : ∫ u in Set.Ioi h, ‖f2 u‖ ≤ 1 / (4 * Real.pi ^ 2 * h) := by
    have hdom_int : IntegrableOn (fun u : ℝ => (4 * Real.pi ^ 2)⁻¹ * (u ^ 2)⁻¹) (Set.Ioi h) := by
      have hpow : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Set.Ioi h) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) hh
      refine IntegrableOn.congr_fun (hpow.const_mul (4 * Real.pi ^ 2)⁻¹) (fun u hu => ?_) measurableSet_Ioi
      have hu0 : (0 : ℝ) < u := lt_trans hh hu
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le, Real.rpow_natCast]
    have hmono : ∫ u in Set.Ioi h, ‖f2 u‖ ≤
        ∫ u in Set.Ioi h, (4 * Real.pi ^ 2)⁻¹ * (u ^ 2)⁻¹ := by
      refine setIntegral_mono_on hf2_int.norm.integrableOn hdom_int measurableSet_Ioi fun u hu => ?_
      have hu0 : 0 < u := lt_trans hh hu
      dsimp only [f2]
      rw [norm_div, norm_pow, norm_archDen_sq]
      have hnum : ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ)))‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ))).re = 0 := by
          have : -(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ)) =
              ((-(2 * Real.pi * v * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.mul_I_re, Complex.ofReal_im]; ring
        rw [hre, Real.exp_zero]
      rw [hnum, one_div, ← mul_inv]
      apply inv_anti₀ (by positivity)
      nlinarith [sq_nonneg a]
    have hval : ∫ u in Set.Ioi h, (4 * Real.pi ^ 2)⁻¹ * (u ^ 2)⁻¹ = 1 / (4 * Real.pi ^ 2 * h) := by
      rw [integral_const_mul]
      have h1 : ∫ u in Set.Ioi h, (u ^ 2)⁻¹ = h⁻¹ := by
        have h2 := integral_Ioi_rpow_of_lt (a := -2) (c := h) (by norm_num) hh
        have hcongr : ∫ u in Set.Ioi h, (u ^ 2)⁻¹ = ∫ u in Set.Ioi h, u ^ (-2 : ℝ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
          have hu0 : 0 < u := lt_trans hh hu
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le, Real.rpow_natCast]
        rw [hcongr, h2]
        have h3 : h ^ ((-2 : ℝ) + 1) = h⁻¹ := by
          rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
        rw [h3]; ring
      rw [h1]; field_simp [Real.pi_ne_zero, hh.ne']
    linarith
  have htail_Iic : ∫ u in Set.Iic (-h), ‖f2 u‖ ≤ 1 / (4 * Real.pi ^ 2 * h) := by
    have heven : ∀ u : ℝ, ‖f2 (-u)‖ = ‖f2 u‖ := fun u => by
      dsimp only [f2]
      rw [norm_div, norm_div, norm_pow, norm_pow, norm_archDen_sq, norm_archDen_sq]
      have h1 : ∀ w : ℝ, ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (w : ℂ)))‖ = 1 := by
        intro w; rw [Complex.norm_exp]
        have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (w : ℂ))).re = 0 := by
          have : -(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (w : ℂ)) =
              ((-(2 * Real.pi * v * w) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.mul_I_re, Complex.ofReal_im]; ring
        rw [hre, Real.exp_zero]
      rw [h1 (-u), h1 u]
      congr 2; ring
    have hch : ∫ u in Set.Iic (-h), ‖f2 u‖ = ∫ u in Set.Ioi h, ‖f2 u‖ := by
      rw [setIntegral_congr_set Iio_ae_eq_Iic.symm,
        ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_neg_eq_self ((Set.Iio (-h)).indicator (fun u => ‖f2 u‖))]
      congr 1; ext u
      by_cases hu : u ∈ Set.Ioi h
      · have h1 : -u ∈ Set.Iio (-h) := by simp [Set.mem_Iio, Set.mem_Ioi.mp hu]
        simp [Set.indicator_of_mem h1, Set.indicator_of_mem hu, heven u]
      · have h1 : -u ∉ Set.Iio (-h) := by simp only [Set.mem_Iio, Set.mem_Ioi] at hu ⊢; linarith
        simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem hu]
    rw [hch]; exact htail_Ioi
  have htail : ‖(∫ u in -h..h, f2 u) - ∫ u : ℝ, f2 u‖ ≤ 1 / (2 * Real.pi ^ 2 * h) := by
    have hdiff : (∫ u in -h..h, f2 u) - ∫ u : ℝ, f2 u =
        -((∫ u in Set.Iic (-h), f2 u) + (∫ u in Set.Ioi h, f2 u)) := by
      rw [intervalIntegral.integral_of_le (by linarith : -h ≤ h)]
      have hcomp := integral_add_compl (s := Set.Ioc (-h) h) measurableSet_Ioc hf2_int
      rw [compl_Ioc, setIntegral_union (Set.disjoint_left.mpr fun u h1 h2 => by
        simp only [Set.mem_Iic, Set.mem_Ioi] at h1 h2; linarith)
        measurableSet_Ioi hf2_int.integrableOn hf2_int.integrableOn] at hcomp
      linear_combination hcomp
    rw [hdiff, norm_neg]
    calc ‖(∫ u in Set.Iic (-h), f2 u) + (∫ u in Set.Ioi h, f2 u)‖
        ≤ ‖∫ u in Set.Iic (-h), f2 u‖ + ‖∫ u in Set.Ioi h, f2 u‖ := norm_add_le _ _
      _ ≤ (∫ u in Set.Iic (-h), ‖f2 u‖) + (∫ u in Set.Ioi h, ‖f2 u‖) :=
          by exact add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)
      _ ≤ 1 / (4 * Real.pi ^ 2 * h) + 1 / (4 * Real.pi ^ 2 * h) := add_le_add htail_Iic htail_Ioi
      _ = 1 / (2 * Real.pi ^ 2 * h) := by ring
  -- Step 5: Combine boundary + tail
  have hcomb : archOne a v h - expRayVal a v =
      (H h - H (-h)) + (v : ℂ)⁻¹ * ((∫ u in -h..h, f2 u) - ∫ u : ℝ, f2 u) := by
    rw [hibp, hfull, mul_sub, inv_mul_cancel_left₀ hvc]
    ring
  rw [hcomb]
  have hterm2 : ‖(v : ℂ)⁻¹ * ((∫ u in -h..h, f2 u) - ∫ u : ℝ, f2 u)‖ ≤
      1 / (2 * Real.pi ^ 2 * |v| * h) := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have hv_pos : 0 < |v| := abs_pos.mpr hv
    calc |v|⁻¹ * ‖(∫ u in -h..h, f2 u) - ∫ u : ℝ, f2 u‖
        ≤ |v|⁻¹ * (1 / (2 * Real.pi ^ 2 * h)) :=
          mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr hv_pos.le)
      _ = 1 / (2 * Real.pi ^ 2 * |v| * h) := by field_simp [Real.pi_ne_zero, hv_pos.ne', hh.ne']
  calc ‖(H h - H (-h)) + (v : ℂ)⁻¹ * ((∫ u in -h..h, f2 u) - ∫ u : ℝ, f2 u)‖
      ≤ ‖H h - H (-h)‖ + ‖(v : ℂ)⁻¹ * ((∫ u in -h..h, f2 u) - ∫ u : ℝ, f2 u)‖ := norm_add_le _ _
    _ ≤ 1 / (2 * Real.pi ^ 2 * |v| * h) + 1 / (2 * Real.pi ^ 2 * |v| * h) :=
        by exact add_le_add hbdry hterm2
    _ = 1 / (Real.pi ^ 2 * |v| * h) := by ring

lemma smoothBox_integrable {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) :
    Integrable (smoothBox σ a b) volume := by
  have hK_cont : Continuous (fun p : ℝ × ℝ => gaussKernel σ (p.1 - p.2)) :=
    gaussKernel_continuous.comp (continuous_fst.sub continuous_snd)
  have hK_int : Integrable (fun p : ℝ × ℝ => gaussKernel σ (p.1 - p.2))
      (volume.prod (volume.restrict (Set.Ioc a b))) := by
    refine (MeasureTheory.integrable_prod_iff' hK_cont.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun s => (gaussKernel_integrable hσ).comp_sub_right s
    · have hconst : (fun s : ℝ => ∫ v : ℝ, ‖gaussKernel σ (v - s)‖) = fun _ => (1 : ℝ) := by
        ext s
        have hnn : ∀ v, ‖gaussKernel σ (v - s)‖ = gaussKernel σ (v - s) := fun v => by
          rw [Real.norm_eq_abs, abs_of_nonneg (gaussKernel_nonneg hσ _)]
        simp_rw [hnn]
        rw [MeasureTheory.integral_sub_right_eq_self (μ := volume) (gaussKernel σ) s,
          integral_gaussKernel hσ]
      rw [hconst]
      exact integrable_const (1 : ℝ)
  have h := hK_int.integral_prod_left
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  unfold smoothBox
  exact (intervalIntegral.integral_of_le hab).symm

private lemma smoothBox_integral_eq_len {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) :
    ∫ v : ℝ, smoothBox σ a b v = b - a := by
  have hK_cont : Continuous (fun p : ℝ × ℝ => gaussKernel σ (p.1 - p.2)) :=
    gaussKernel_continuous.comp (continuous_fst.sub continuous_snd)
  have hK_int : Integrable (fun p : ℝ × ℝ => gaussKernel σ (p.1 - p.2))
      (volume.prod (volume.restrict (Set.Ioc a b))) := by
    refine (MeasureTheory.integrable_prod_iff' hK_cont.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun s => (gaussKernel_integrable hσ).comp_sub_right s
    · have hconst : (fun s : ℝ => ∫ v : ℝ, ‖gaussKernel σ (v - s)‖) = fun _ => (1 : ℝ) := by
        ext s
        have hnn : ∀ v, ‖gaussKernel σ (v - s)‖ = gaussKernel σ (v - s) := fun v => by
          rw [Real.norm_eq_abs, abs_of_nonneg (gaussKernel_nonneg hσ _)]
        simp_rw [hnn]
        rw [MeasureTheory.integral_sub_right_eq_self (μ := volume) (gaussKernel σ) s,
          integral_gaussKernel hσ]
      rw [hconst]
      exact integrable_const (1 : ℝ)
  have hrew : (fun v : ℝ => smoothBox σ a b v) = fun v : ℝ => ∫ s in Set.Ioc a b, gaussKernel σ (v - s) := by
    ext v; unfold smoothBox; exact intervalIntegral.integral_of_le hab
  rw [hrew, MeasureTheory.integral_integral_swap hK_int]
  have hinner : ∀ s : ℝ, ∫ v : ℝ, gaussKernel σ (v - s) = 1 := fun s => by
    rw [MeasureTheory.integral_sub_right_eq_self (μ := volume) (gaussKernel σ) s,
      integral_gaussKernel hσ]
  simp_rw [hinner]
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith)]

/-- Integral of `smoothBox σ a b v * ‖archOne N⁻¹ (c ± v) h - expRayVal N⁻¹ (c ± v)‖` over `ℝ`. -/
private lemma integral_smoothBox_archOne_err {N σ a b h : ℝ} (hN : 3 ≤ N) (hσ : 0 < σ)
    (hab : a ≤ b) (hba : b - a ≤ 3 * N) (hh : 0 < h) (hinv_lo : 1 ≤ h⁻¹) (hinv_hi : h⁻¹ ≤ N)
    (hNh : 1 + 2 * Real.pi * N * h ≤ (3 * N) ^ 2) (c sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∫ v : ℝ, smoothBox σ a b v *
        ‖archOne N⁻¹ (c + sgn * v) h - expRayVal N⁻¹ (c + sgn * v)‖ ≤
      16 * h⁻¹ * Real.log (3 * N) := by
  have hN0 : 0 < N := by linarith
  have hL_ge1 : 1 ≤ Real.log (3 * N) := by
    have : Real.exp 1 ≤ 3 * N := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at this
  let δ := h⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr hh
  let M := 1 + Real.log (1 + 2 * Real.pi * h / N⁻¹)
  have hM_le : M ≤ 3 * Real.log (3 * N) := by
    dsimp only [M]
    rw [div_inv_eq_mul, show 2 * Real.pi * h * N = 2 * Real.pi * N * h by ring]
    have hlog : Real.log (1 + 2 * Real.pi * N * h) ≤ 2 * Real.log (3 * N) := by
      calc Real.log (1 + 2 * Real.pi * N * h)
          ≤ Real.log ((3 * N) ^ 2) := Real.log_le_log (by positivity) hNh
        _ = 2 * Real.log (3 * N) := by rw [Real.log_pow]; norm_num
    linarith
  let g : ℝ → ℝ := fun v =>
    smoothBox σ a b v * ‖archOne N⁻¹ (c + sgn * v) h - expRayVal N⁻¹ (c + sgn * v)‖
  let u : ℝ → ℝ := fun v => c + sgn * v
  have hg_nn : ∀ v, 0 ≤ g v := fun v =>
    mul_nonneg (smoothBox_nonneg hσ hab v) (norm_nonneg _)
  have hg_meas : AEStronglyMeasurable g volume := by
    have harch_cont : Continuous (fun v : ℝ => archOne N⁻¹ (u v) h) := by
      unfold archOne
      have hcu : Continuous u := by dsimp only [u]; fun_prop
      have hnum2 : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (u p.1 : ℂ) * (p.2 : ℂ)))) :=
        Complex.continuous_exp.comp
          ((((continuous_const.mul (Complex.continuous_ofReal.comp (hcu.comp continuous_fst))).mul
            (Complex.continuous_ofReal.comp continuous_snd))).neg)
      have hden2 : Continuous (fun p : ℝ × ℝ =>
          (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (p.2 : ℂ) * Complex.I)) :=
        continuous_const.sub ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const)
      have h2 : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (u p.1 : ℂ) * (p.2 : ℂ))) /
            (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (p.2 : ℂ) * Complex.I)) :=
        hnum2.div hden2 fun p => archDen_ne_zero (inv_pos.mpr hN0) p.2
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 (-h) h
    have hexp_meas : Measurable (fun v : ℝ => expRayVal N⁻¹ (u v)) := by
      unfold expRayVal
      have hmu : Measurable u := by dsimp only [u]; fun_prop
      exact Measurable.ite (measurableSet_lt measurable_const hmu) (by fun_prop) measurable_const
    exact (smoothBox_continuous hσ).aestronglyMeasurable.mul
      ((harch_cont.measurable.sub hexp_meas).norm.aestronglyMeasurable)
  -- Pointwise bound on `‖archOne - expRayVal‖`
  have herr_all : ∀ v : ℝ, ‖archOne N⁻¹ (u v) h - expRayVal N⁻¹ (u v)‖ ≤ M + 1 := fun v =>
    (norm_sub_le _ _).trans (add_le_add (norm_archOne_le (inv_pos.mpr hN0) hh (u v))
      (norm_expRayVal_le_one (inv_pos.mpr hN0) (u v)))
  have herr_far : ∀ v : ℝ, u v ≠ 0 → ‖archOne N⁻¹ (u v) h - expRayVal N⁻¹ (u v)‖ ≤ δ / |u v| := by
    intro v huv
    have h1 := norm_archOne_sub_expRayVal_le (inv_pos.mpr hN0) hh huv
    have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    calc ‖archOne N⁻¹ (u v) h - expRayVal N⁻¹ (u v)‖
        ≤ 1 / (Real.pi ^ 2 * |u v| * h) := h1
      _ ≤ 1 / (1 * |u v| * h) := one_div_le_one_div_of_le (by positivity)
          (by have hpos_uh : 0 < |u v| * h := mul_pos (abs_pos.mpr huv) hh; nlinarith)
      _ = δ / |u v| := by dsimp only [δ]; field_simp [hh.ne', (abs_pos.mpr huv).ne']
  -- Split `ℝ` into `S1 = {|u v| ≤ δ}`, `S2 = {δ < |u v| ≤ 4N}`, `S3 = {4N < |u v|}`
  let S1 : Set ℝ := {v : ℝ | |u v| ≤ δ}
  let S2 : Set ℝ := {v : ℝ | δ < |u v| ∧ |u v| ≤ 4 * N}
  let S3 : Set ℝ := {v : ℝ | 4 * N < |u v|}
  have hmu : Measurable u := by dsimp only [u]; fun_prop
  have hS1m : MeasurableSet S1 := measurableSet_le hmu.abs measurable_const
  have hS2m : MeasurableSet S2 :=
    (measurableSet_lt measurable_const hmu.abs).inter (measurableSet_le hmu.abs measurable_const)
  have hS3m : MeasurableSet S3 := measurableSet_lt measurable_const hmu.abs
  have hg_int : Integrable g := by
    have hdom := (smoothBox_integrable hσ hab).const_mul (M + 1)
    refine hdom.mono' hg_meas (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn v)]
    calc smoothBox σ a b v * ‖archOne N⁻¹ (u v) h - expRayVal N⁻¹ (u v)‖
        ≤ smoothBox σ a b v * (M + 1) :=
          mul_le_mul_of_nonneg_left (herr_all v) (smoothBox_nonneg hσ hab v)
      _ = (M + 1) * smoothBox σ a b v := by ring
  -- Change of variables helper: `u v = c + sgn * v` is measure-preserving on `ℝ`!
  have hu_emb : MeasurableEmbedding u := by
    rcases hsgn with rfl | rfl
    · have heq : u = fun v => c + v := by ext v; dsimp [u]; ring
      rw [heq]; exact (Homeomorph.addLeft c).measurableEmbedding
    · have heq : u = (Homeomorph.neg ℝ).trans (Homeomorph.addLeft c) := by
        ext v; dsimp [u]; ring
      rw [heq]; exact ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft c)).measurableEmbedding
  have hmp : MeasurePreserving u volume volume := by
    rcases hsgn with rfl | rfl
    · have heq : u = fun v => c + v := by ext v; dsimp [u]; ring
      rw [heq]; exact MeasureTheory.measurePreserving_add_left volume c
    · have heq : u = (fun v : ℝ => c + v) ∘ (fun v : ℝ => -v) := by ext v; dsimp [u]; ring
      rw [heq]
      exact (MeasureTheory.measurePreserving_add_left volume c).comp (Measure.measurePreserving_neg volume)
  -- Integral on `S1`: `≤ (M + 1) * vol(S1) = (M + 1) * 2δ`
  have hI1 : ∫ v in S1, g v ≤ 2 * δ * (M + 1) := by
    have h1 : ∫ v in S1, g v ≤ ∫ _v in S1, (M + 1 : ℝ) := by
      have hvol : volume S1 = ENNReal.ofReal (2 * δ) := by
        have hpre : S1 = u ⁻¹' Set.Icc (-δ) δ := by
          ext v; simp [S1, Set.mem_Icc, abs_le]
        rw [hpre, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
        congr 1; ring
      have hfin : volume S1 < ⊤ := by rw [hvol]; exact ENNReal.ofReal_lt_top
      haveI : IsFiniteMeasure (volume.restrict S1) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
      refine setIntegral_mono_on hg_int.integrableOn (integrable_const _) hS1m fun v _ => ?_
      calc g v ≤ 1 * (M + 1) :=
            mul_le_mul (smoothBox_le_one hσ hab v) (herr_all v) (norm_nonneg _) zero_le_one
        _ = M + 1 := one_mul _
    have hvol : (volume.real S1) = 2 * δ := by
      have hpre : S1 = u ⁻¹' Set.Icc (-δ) δ := by
        ext v; simp [S1, Set.mem_Icc, abs_le]
      rw [Measure.real_def, hpre, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [setIntegral_const, smul_eq_mul, hvol] at h1
    exact h1
  -- Integral on `S2`: `≤ ∫_{δ < |w| ≤ 4N} (δ / |w|) dw = 2 δ log (4N / δ) ≤ 2 δ log (4N) ≤ 3 δ log (3N)`
  have hI2 : ∫ v in S2, g v ≤ 2 * δ * Real.log (4 * N) := by
    have hpre : S2 = u ⁻¹' (Set.Ico (-4 * N) (-δ) ∪ Set.Ioc δ (4 * N)) := by
      ext v
      simp only [S2, Set.mem_preimage, Set.mem_union, Set.mem_Ico, Set.mem_Ioc, Set.mem_ofPred_eq]
      constructor
      · intro ⟨h1, h2⟩
        rw [lt_abs] at h1; rw [abs_le] at h2
        rcases h1 with h1 | h1
        · right; exact ⟨h1, h2.2⟩
        · left; exact ⟨by linarith, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨lt_abs.mpr (Or.inr (by linarith)), abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · exact ⟨lt_abs.mpr (Or.inl h1), abs_le.mpr ⟨by linarith, h2⟩⟩
    let T := Set.Ico (-4 * N) (-δ) ∪ Set.Ioc δ (4 * N)
    have hTm : MeasurableSet T := measurableSet_Ico.union measurableSet_Ioc
    have hinv_int : IntegrableOn (fun w : ℝ => δ / |w|) T := by
      have h1 : IntegrableOn (fun w : ℝ => δ / |w|) (Set.Ioc δ (4 * N)) := by
        refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
        refine continuousOn_const.div continuous_abs.continuousOn fun w hw => ?_
        have : δ ≤ w := hw.1
        exact (abs_pos.mpr (by linarith)).ne'
      have h2 : IntegrableOn (fun w : ℝ => δ / |w|) (Set.Ico (-4 * N) (-δ)) := by
        refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ico_subset_Icc_self
        refine continuousOn_const.div continuous_abs.continuousOn fun w hw => ?_
        have : w ≤ -δ := hw.2
        exact (abs_pos.mpr (by linarith)).ne'
      exact h2.union h1
    have hdom_int : IntegrableOn (fun v : ℝ => δ / |u v|) S2 := by
      rw [hpre]
      exact (hmp.integrableOn_comp_preimage hu_emb).mpr hinv_int
    have hmono : ∫ v in S2, g v ≤ ∫ v in S2, δ / |u v| := by
      refine setIntegral_mono_on hg_int.integrableOn hdom_int hS2m fun v hv => ?_
      have hv1 : δ < |u v| := hv.1
      have huv : u v ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hv1; linarith
      calc g v ≤ 1 * (δ / |u v|) :=
            mul_le_mul (smoothBox_le_one hσ hab v) (herr_far v huv) (norm_nonneg _) zero_le_one
        _ = δ / |u v| := one_mul _
    have hcov : ∫ v in S2, δ / |u v| = ∫ w in T, δ / |w| := by
      rw [hpre]
      exact hmp.setIntegral_preimage_emb hu_emb (fun w => δ / |w|) T
    have hdisj : Disjoint (Set.Ico (-4 * N) (-δ)) (Set.Ioc δ (4 * N)) :=
      Set.disjoint_left.mpr fun w h1 h2 => by linarith [h1.2, h2.1]
    have h1 : IntegrableOn (fun w : ℝ => δ / |w|) (Set.Ioc δ (4 * N)) :=
      hinv_int.mono_set Set.subset_union_right
    have h2 : IntegrableOn (fun w : ℝ => δ / |w|) (Set.Ico (-4 * N) (-δ)) :=
      hinv_int.mono_set Set.subset_union_left
    have hT_eq : ∫ w in T, δ / |w| = 2 * (δ * Real.log (4 * N / δ)) := by
      rw [setIntegral_union hdisj measurableSet_Ioc h2 h1]
      have hpos_int : ∫ w in Set.Ioc δ (4 * N), δ / |w| = δ * Real.log (4 * N / δ) := by
        have hcongr : ∫ w in Set.Ioc δ (4 * N), δ / |w| = ∫ w in δ..(4 * N), δ * w⁻¹ := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          refine setIntegral_congr_fun measurableSet_Ioc fun w hw => ?_
          rw [abs_of_pos (lt_trans hδ_pos hw.1), div_eq_mul_inv]
        rw [hcongr, intervalIntegral.integral_const_mul,
          integral_inv_of_pos hδ_pos (by linarith)]
      have hneg_int : ∫ w in Set.Ico (-4 * N) (-δ), δ / |w| = ∫ w in Set.Ioc δ (4 * N), δ / |w| := by
        rw [← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ioc,
          ← MeasureTheory.integral_neg_eq_self ((Set.Ico (-4 * N) (-δ)).indicator (fun w => δ / |w|))]
        congr 1; ext w
        by_cases hw : w ∈ Set.Ioc δ (4 * N)
        · have h1' : -w ∈ Set.Ico (-4 * N) (-δ) := ⟨by linarith [hw.2], by linarith [hw.1]⟩
          rw [Set.indicator_of_mem h1', Set.indicator_of_mem hw, abs_neg]
        · have h1' : -w ∉ Set.Ico (-4 * N) (-δ) := fun hm => hw ⟨by linarith [hm.2], by linarith [hm.1]⟩
          rw [Set.indicator_of_notMem h1', Set.indicator_of_notMem hw]
      rw [hneg_int, hpos_int]; ring
    have hlog_le : Real.log (4 * N / δ) ≤ Real.log (4 * N) :=
      Real.log_le_log (by positivity) (div_le_self (by positivity) hinv_lo)
    calc ∫ v in S2, g v ≤ ∫ w in T, δ / |w| := hmono.trans_eq hcov
      _ = 2 * (δ * Real.log (4 * N / δ)) := hT_eq
      _ ≤ 2 * (δ * Real.log (4 * N)) := by nlinarith
      _ = 2 * δ * Real.log (4 * N) := by ring
  -- Integral on `S3`: `≤ (δ / (4N)) * ∫_ℝ smoothBox = (δ / (4N)) * (b - a) ≤ δ`
  have hI3 : ∫ v in S3, g v ≤ δ := by
    have hmono : ∫ v in S3, g v ≤ ∫ v in S3, (δ / (4 * N)) * smoothBox σ a b v := by
      refine setIntegral_mono_on hg_int.integrableOn
        ((smoothBox_integrable hσ hab).const_mul _).integrableOn hS3m fun v hv => ?_
      have hv' : 4 * N < |u v| := hv
      have huv : u v ≠ 0 := by intro h0; rw [h0, abs_zero] at hv'; linarith
      have h1 : δ / |u v| ≤ δ / (4 * N) :=
        div_le_div_of_nonneg_left hδ_pos.le (by positivity) (le_of_lt hv)
      calc g v ≤ smoothBox σ a b v * (δ / |u v|) :=
            mul_le_mul_of_nonneg_left (herr_far v huv) (smoothBox_nonneg hσ hab v)
        _ ≤ smoothBox σ a b v * (δ / (4 * N)) :=
            mul_le_mul_of_nonneg_left h1 (smoothBox_nonneg hσ hab v)
        _ = (δ / (4 * N)) * smoothBox σ a b v := by ring
    have hle_full : ∫ v in S3, (δ / (4 * N)) * smoothBox σ a b v ≤ (δ / (4 * N)) * (b - a) := by
      calc ∫ v in S3, (δ / (4 * N)) * smoothBox σ a b v
          ≤ ∫ v : ℝ, (δ / (4 * N)) * smoothBox σ a b v :=
            setIntegral_le_integral ((smoothBox_integrable hσ hab).const_mul _)
              (Filter.Eventually.of_forall fun v => mul_nonneg (by positivity) (smoothBox_nonneg hσ hab v))
        _ = (δ / (4 * N)) * ∫ v : ℝ, smoothBox σ a b v := integral_const_mul _ _
        _ = (δ / (4 * N)) * (b - a) := by rw [smoothBox_integral_eq_len hσ hab]
    have h34 : (δ / (4 * N)) * (b - a) ≤ δ := by
      calc (δ / (4 * N)) * (b - a) ≤ (δ / (4 * N)) * (3 * N) :=
            mul_le_mul_of_nonneg_left hba (by positivity)
        _ = (3 / 4 : ℝ) * δ := by field_simp [hN0.ne']
        _ ≤ δ := by linarith
    exact hmono.trans (hle_full.trans h34)
  -- Recombine `ℝ = S1 ∪ S2 ∪ S3`
  have hunion : S1 ∪ S2 ∪ S3 = Set.univ := by
    ext v; simp only [Set.mem_union, Set.mem_univ, iff_true, S1, S2, S3, Set.mem_ofPred_eq]
    by_cases h1 : |u v| ≤ δ
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : |u v| ≤ 4 * N
      · exact Or.inl (Or.inr ⟨lt_of_not_ge h1, h2⟩)
      · exact Or.inr (lt_of_not_ge h2)
  have hd12 : Disjoint S1 S2 := Set.disjoint_left.mpr fun v h1 h2 => by
    change |u v| ≤ δ at h1; change δ < |u v| ∧ |u v| ≤ 4 * N at h2; linarith [h1, h2.1]
  have hd123 : Disjoint (S1 ∪ S2) S3 := Set.disjoint_left.mpr fun v h12 h3 => by
    change 4 * N < |u v| at h3
    rcases h12 with h1 | h2
    · change |u v| ≤ δ at h1; linarith [h1, h3, hinv_hi]
    · change δ < |u v| ∧ |u v| ≤ 4 * N at h2; linarith [h2.2, h3]
  have htot : ∫ v : ℝ, g v = (∫ v in S1, g v) + (∫ v in S2, g v) + (∫ v in S3, g v) := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hd123 hS3m hg_int.integrableOn hg_int.integrableOn,
      setIntegral_union hd12 hS2m hg_int.integrableOn hg_int.integrableOn]
  have hlog4 : Real.log (4 * N) ≤ 2 * Real.log (3 * N) := by
    have h4le : 4 * N ≤ (3 * N) ^ 2 := by nlinarith
    calc Real.log (4 * N) ≤ Real.log ((3 * N) ^ 2) := Real.log_le_log (by positivity) h4le
      _ = 2 * Real.log (3 * N) := by rw [Real.log_pow]; norm_num
  rw [htot]
  nlinarith [hI1, hI2, hI3, hM_le, hlog4, hL_ge1, hδ_pos]

set_option maxHeartbeats 400000 in
/-- Archimedean approximation of `∫_ℝ smoothBox σ a b v * archOne(v) * archOne(n - v) dv`. -/
lemma norm_integral_smoothBox_archOne_prod_sub {N σ a b h : ℝ} {n : ℕ}
    (hN : 3 ≤ N) (hσ : 0 < σ) (hab : a ≤ b) (hba : b - a ≤ 3 * N)
    (hh : 0 < h) (hinv_lo : 1 ≤ h⁻¹) (hinv_hi : h⁻¹ ≤ N)
    (hNh : 1 + 2 * Real.pi * N * h ≤ (3 * N) ^ 2) :
    ‖(∫ v : ℝ, ((smoothBox σ a b v : ℝ) : ℂ) *
          archOne N⁻¹ v h * archOne N⁻¹ ((n : ℝ) - v) h) -
        Complex.exp (-(n : ℝ) / N) * ((∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a b v : ℝ) : ℂ)‖ ≤
      64 * h⁻¹ * (Real.log (3 * N)) ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hL_ge1 : 1 ≤ Real.log (3 * N) := by
    have : Real.exp 1 ≤ 3 * N := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at this
  have hM_le : 1 + Real.log (1 + 2 * Real.pi * h / N⁻¹) ≤ 3 * Real.log (3 * N) := by
    rw [div_inv_eq_mul, show 2 * Real.pi * h * N = 2 * Real.pi * N * h by ring]
    have hlog : Real.log (1 + 2 * Real.pi * N * h) ≤ 2 * Real.log (3 * N) := by
      calc Real.log (1 + 2 * Real.pi * N * h)
          ≤ Real.log ((3 * N) ^ 2) := Real.log_le_log (by positivity) hNh
        _ = 2 * Real.log (3 * N) := by rw [Real.log_pow]; norm_num
    linarith
  -- Step 1: Identify `∫_ℝ smoothBox(v) * expRayVal(v) * expRayVal(n - v) dv`
  have hmain : ∫ v : ℝ, ((smoothBox σ a b v : ℝ) : ℂ) *
        expRayVal N⁻¹ v * expRayVal N⁻¹ ((n : ℝ) - v) =
      Complex.exp (-(n : ℝ) / N) * ((∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a b v : ℝ) : ℂ) := by
    have hfun : (fun v : ℝ => ((smoothBox σ a b v : ℝ) : ℂ) *
          expRayVal N⁻¹ v * expRayVal N⁻¹ ((n : ℝ) - v)) =
        (Set.Ioo (0 : ℝ) (n : ℝ)).indicator
          (fun v : ℝ => Complex.exp (-(n : ℝ) / N) * ((smoothBox σ a b v : ℝ) : ℂ)) := by
      ext v
      by_cases hv : v ∈ Set.Ioo (0 : ℝ) (n : ℝ)
      · have h1 : 0 < v := hv.1
        have h2 : 0 < (n : ℝ) - v := sub_pos.mpr hv.2
        rw [Set.indicator_of_mem hv]
        unfold expRayVal
        rw [ite_eq_left h1, ite_eq_left h2, mul_assoc, ← Complex.exp_add]
        rw [mul_comm]
        congr 2
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hN0.ne']
        ring
      · rw [Set.indicator_of_notMem hv]
        unfold expRayVal
        by_cases h1 : 0 < v
        · have h2 : ¬ (0 < (n : ℝ) - v) := fun h => hv ⟨h1, sub_pos.mp h⟩
          rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, mul_zero, zero_mul]
    rw [hfun, integral_indicator measurableSet_Ioo, integral_const_mul,
      setIntegral_congr_set Ioo_ae_eq_Ioc,
      intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
    congr 1
    change ∫ v in Set.Ioc (0 : ℝ) (n : ℝ), Complex.ofRealCLM (smoothBox σ a b v) =
      Complex.ofRealCLM (∫ v in Set.Ioc (0 : ℝ) (n : ℝ), smoothBox σ a b v)
    exact Complex.ofRealCLM.integral_comp_comm (smoothBox_integrable hσ hab).integrableOn
  rw [← hmain]
  -- Step 2: Subtract and apply triangle inequality
  have hcont_arch : Continuous (fun v : ℝ => archOne N⁻¹ v h) := by
    unfold archOne
    have hnum2 : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (p.1 : ℂ) * (p.2 : ℂ)))) :=
      Complex.continuous_exp.comp
        (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
          (Complex.continuous_ofReal.comp continuous_snd)).neg)
    have hden2 : Continuous (fun p : ℝ × ℝ =>
        (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (p.2 : ℂ) * Complex.I)) :=
      continuous_const.sub ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const)
    have h2 : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (p.1 : ℂ) * (p.2 : ℂ))) /
          (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (p.2 : ℂ) * Complex.I)) :=
      hnum2.div hden2 fun p => archDen_ne_zero (inv_pos.mpr hN0) p.2
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 (-h) h
  have hint1 : Integrable (fun v : ℝ => ((smoothBox σ a b v : ℝ) : ℂ) *
      archOne N⁻¹ v h * archOne N⁻¹ ((n : ℝ) - v) h) := by
    have hdom := (smoothBox_integrable hσ hab).const_mul ((3 * Real.log (3 * N)) ^ 2)
    refine hdom.mono'
      (((Complex.continuous_ofReal.comp (smoothBox_continuous hσ)).mul hcont_arch).mul
        (hcont_arch.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (smoothBox_nonneg hσ hab v)]
    have hb1 := (norm_archOne_le (inv_pos.mpr hN0) hh v).trans hM_le
    have hb2 := (norm_archOne_le (inv_pos.mpr hN0) hh ((n : ℝ) - v)).trans hM_le
    have hnn := smoothBox_nonneg hσ hab v
    nlinarith [mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)]
  have hint2 : Integrable (fun v : ℝ => ((smoothBox σ a b v : ℝ) : ℂ) *
      expRayVal N⁻¹ v * expRayVal N⁻¹ ((n : ℝ) - v)) := by
    have hmeas : Measurable (fun v : ℝ => expRayVal N⁻¹ v) := by
      unfold expRayVal
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const
    have hdom := smoothBox_integrable hσ hab
    refine hdom.mono'
      (((Complex.continuous_ofReal.comp (smoothBox_continuous hσ)).measurable.mul hmeas).mul
        (hmeas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (smoothBox_nonneg hσ hab v)]
    have hb1 := norm_expRayVal_le_one (inv_pos.mpr hN0) v
    have hb2 := norm_expRayVal_le_one (inv_pos.mpr hN0) ((n : ℝ) - v)
    have hnn := smoothBox_nonneg hσ hab v
    calc smoothBox σ a b v * ‖expRayVal N⁻¹ v‖ * ‖expRayVal N⁻¹ ((n : ℝ) - v)‖
        ≤ smoothBox σ a b v * 1 * 1 := by gcongr
      _ = smoothBox σ a b v := by ring
  rw [← integral_sub hint1 hint2]
  -- Pointwise bound: `‖A B - C D‖ ≤ ‖A - C‖ * ‖B‖ + ‖C‖ * ‖B - D‖`
  let e1 : ℝ → ℝ := fun v => smoothBox σ a b v *
    ‖archOne N⁻¹ (0 + 1 * v) h - expRayVal N⁻¹ (0 + 1 * v)‖
  let e2 : ℝ → ℝ := fun v => smoothBox σ a b v *
    ‖archOne N⁻¹ ((n : ℝ) + (-1) * v) h - expRayVal N⁻¹ ((n : ℝ) + (-1) * v)‖
  have he1_int : Integrable e1 := by
    have hdom := (smoothBox_integrable hσ hab).const_mul (3 * Real.log (3 * N) + 1)
    have hmeas : Measurable (fun v : ℝ => expRayVal N⁻¹ (0 + 1 * v)) := by
      unfold expRayVal
      exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
    refine hdom.mono'
      ((smoothBox_continuous hσ).aestronglyMeasurable.mul
        (((hcont_arch.comp (by fun_prop)).measurable.sub hmeas).norm.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (smoothBox_nonneg hσ hab v) (norm_nonneg _))]
    have hbd : ‖archOne N⁻¹ (0 + 1 * v) h - expRayVal N⁻¹ (0 + 1 * v)‖ ≤ 3 * Real.log (3 * N) + 1 :=
      (norm_sub_le _ _).trans (add_le_add ((norm_archOne_le (inv_pos.mpr hN0) hh _).trans hM_le)
        (norm_expRayVal_le_one (inv_pos.mpr hN0) _))
    nlinarith [smoothBox_nonneg hσ hab v]
  have he2_int : Integrable e2 := by
    have hdom := (smoothBox_integrable hσ hab).const_mul (3 * Real.log (3 * N) + 1)
    have hmeas : Measurable (fun v : ℝ => expRayVal N⁻¹ ((n : ℝ) + (-1) * v)) := by
      unfold expRayVal
      exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
    refine hdom.mono'
      ((smoothBox_continuous hσ).aestronglyMeasurable.mul
        (((hcont_arch.comp (by fun_prop)).measurable.sub hmeas).norm.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (smoothBox_nonneg hσ hab v) (norm_nonneg _))]
    have hbd : ‖archOne N⁻¹ ((n : ℝ) + (-1) * v) h - expRayVal N⁻¹ ((n : ℝ) + (-1) * v)‖ ≤
        3 * Real.log (3 * N) + 1 :=
      (norm_sub_le _ _).trans (add_le_add ((norm_archOne_le (inv_pos.mpr hN0) hh _).trans hM_le)
        (norm_expRayVal_le_one (inv_pos.mpr hN0) _))
    nlinarith [smoothBox_nonneg hσ hab v]
  have hpt_diff : ∀ v : ℝ,
      ‖((smoothBox σ a b v : ℝ) : ℂ) * archOne N⁻¹ v h * archOne N⁻¹ ((n : ℝ) - v) h -
        ((smoothBox σ a b v : ℝ) : ℂ) * expRayVal N⁻¹ v * expRayVal N⁻¹ ((n : ℝ) - v)‖ ≤
      (3 * Real.log (3 * N)) * e1 v + e2 v := by
    intro v
    have hfact : ((smoothBox σ a b v : ℝ) : ℂ) * archOne N⁻¹ v h * archOne N⁻¹ ((n : ℝ) - v) h -
        ((smoothBox σ a b v : ℝ) : ℂ) * expRayVal N⁻¹ v * expRayVal N⁻¹ ((n : ℝ) - v) =
        ((smoothBox σ a b v : ℝ) : ℂ) *
          ((archOne N⁻¹ v h - expRayVal N⁻¹ v) * archOne N⁻¹ ((n : ℝ) - v) h +
           expRayVal N⁻¹ v * (archOne N⁻¹ ((n : ℝ) - v) h - expRayVal N⁻¹ ((n : ℝ) - v))) := by
      ring
    rw [hfact, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (smoothBox_nonneg hσ hab v)]
    have h1 := norm_add_le
      ((archOne N⁻¹ v h - expRayVal N⁻¹ v) * archOne N⁻¹ ((n : ℝ) - v) h)
      (expRayVal N⁻¹ v * (archOne N⁻¹ ((n : ℝ) - v) h - expRayVal N⁻¹ ((n : ℝ) - v)))
    rw [norm_mul, norm_mul] at h1
    have hb2 := (norm_archOne_le (inv_pos.mpr hN0) hh ((n : ℝ) - v)).trans hM_le
    have hb3 := norm_expRayVal_le_one (inv_pos.mpr hN0) v
    have hnn := smoothBox_nonneg hσ hab v
    have he1_eq : e1 v = smoothBox σ a b v * ‖archOne N⁻¹ v h - expRayVal N⁻¹ v‖ := by
      dsimp only [e1]; simp
    have he2_eq : e2 v = smoothBox σ a b v *
        ‖archOne N⁻¹ ((n : ℝ) - v) h - expRayVal N⁻¹ ((n : ℝ) - v)‖ := by
      dsimp only [e2]
      rw [show (n : ℝ) + (-1) * v = (n : ℝ) - v by ring]
    rw [he1_eq, he2_eq]
    have hstep1 : ‖archOne N⁻¹ v h - expRayVal N⁻¹ v‖ * ‖archOne N⁻¹ ((n : ℝ) - v) h‖ +
        ‖expRayVal N⁻¹ v‖ * ‖archOne N⁻¹ ((n : ℝ) - v) h - expRayVal N⁻¹ ((n : ℝ) - v)‖ ≤
        3 * Real.log (3 * N) * ‖archOne N⁻¹ v h - expRayVal N⁻¹ v‖ +
        ‖archOne N⁻¹ ((n : ℝ) - v) h - expRayVal N⁻¹ ((n : ℝ) - v)‖ := by
      have ha_le : ‖archOne N⁻¹ v h - expRayVal N⁻¹ v‖ * ‖archOne N⁻¹ ((n : ℝ) - v) h‖ ≤
          3 * Real.log (3 * N) * ‖archOne N⁻¹ v h - expRayVal N⁻¹ v‖ := by
        rw [mul_comm (3 * Real.log (3 * N))]
        exact mul_le_mul_of_nonneg_left hb2 (norm_nonneg _)
      have hb_le : ‖expRayVal N⁻¹ v‖ * ‖archOne N⁻¹ ((n : ℝ) - v) h - expRayVal N⁻¹ ((n : ℝ) - v)‖ ≤
          1 * ‖archOne N⁻¹ ((n : ℝ) - v) h - expRayVal N⁻¹ ((n : ℝ) - v)‖ :=
        mul_le_mul_of_nonneg_right hb3 (norm_nonneg _)
      linarith
    calc smoothBox σ a b v * ‖(archOne N⁻¹ v h - expRayVal N⁻¹ v) * archOne N⁻¹ ((n : ℝ) - v) h +
            expRayVal N⁻¹ v * (archOne N⁻¹ ((n : ℝ) - v) h - expRayVal N⁻¹ ((n : ℝ) - v))‖
        ≤ smoothBox σ a b v * (‖archOne N⁻¹ v h - expRayVal N⁻¹ v‖ * ‖archOne N⁻¹ ((n : ℝ) - v) h‖ +
            ‖expRayVal N⁻¹ v‖ * ‖archOne N⁻¹ ((n : ℝ) - v) h - expRayVal N⁻¹ ((n : ℝ) - v)‖) :=
          mul_le_mul_of_nonneg_left h1 hnn
      _ ≤ smoothBox σ a b v * (3 * Real.log (3 * N) * ‖archOne N⁻¹ v h - expRayVal N⁻¹ v‖ +
            ‖archOne N⁻¹ ((n : ℝ) - v) h - expRayVal N⁻¹ ((n : ℝ) - v)‖) :=
          mul_le_mul_of_nonneg_left hstep1 hnn
      _ = 3 * Real.log (3 * N) * (smoothBox σ a b v * ‖archOne N⁻¹ v h - expRayVal N⁻¹ v‖) +
            smoothBox σ a b v * ‖archOne N⁻¹ ((n : ℝ) - v) h - expRayVal N⁻¹ ((n : ℝ) - v)‖ := by ring
  have hbd1 := integral_smoothBox_archOne_err hN hσ hab hba hh hinv_lo hinv_hi hNh 0 1 (Or.inl rfl)
  have hbd2 := integral_smoothBox_archOne_err hN hσ hab hba hh hinv_lo hinv_hi hNh (n : ℝ) (-1) (Or.inr rfl)
  calc ‖∫ v : ℝ, (((smoothBox σ a b v : ℝ) : ℂ) * archOne N⁻¹ v h * archOne N⁻¹ ((n : ℝ) - v) h -
          ((smoothBox σ a b v : ℝ) : ℂ) * expRayVal N⁻¹ v * expRayVal N⁻¹ ((n : ℝ) - v))‖
      ≤ ∫ v : ℝ, ‖((smoothBox σ a b v : ℝ) : ℂ) * archOne N⁻¹ v h * archOne N⁻¹ ((n : ℝ) - v) h -
          ((smoothBox σ a b v : ℝ) : ℂ) * expRayVal N⁻¹ v * expRayVal N⁻¹ ((n : ℝ) - v)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ v : ℝ, ((3 * Real.log (3 * N)) * e1 v + e2 v) :=
        integral_mono (hint1.sub hint2).norm ((he1_int.const_mul _).add he2_int) hpt_diff
    _ = (3 * Real.log (3 * N)) * (∫ v : ℝ, e1 v) + (∫ v : ℝ, e2 v) := by
        rw [integral_add (he1_int.const_mul _) he2_int, integral_const_mul]
    _ ≤ (3 * Real.log (3 * N)) * (16 * h⁻¹ * Real.log (3 * N)) + 16 * h⁻¹ * Real.log (3 * N) := by
        nlinarith [hbd1, hbd2]
    _ ≤ 64 * h⁻¹ * (Real.log (3 * N)) ^ 2 := by
        have hpos_h : 0 ≤ h⁻¹ := inv_nonneg.mpr hh.le
        have hL2 : Real.log (3 * N) ≤ (Real.log (3 * N)) ^ 2 := by nlinarith [hL_ge1]
        have h16 : 16 * h⁻¹ * Real.log (3 * N) ≤ 16 * h⁻¹ * (Real.log (3 * N)) ^ 2 :=
          mul_le_mul_of_nonneg_left hL2 (by positivity)
        linarith

/-! ### Part 5: Exact Fubini evaluation of the shifted low-modulus major-arc main term -/

/-- Forward Fourier transform identity:
`∫_ℝ smoothBox σ a b v * exp(-2πi v y) dv = smoothBoxHat σ a b y`. -/
lemma fourier_smoothBox_eq_hat {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) (y : ℝ) :
    ∫ v : ℝ, ((smoothBox σ a b v : ℝ) : ℂ) *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (y : ℂ))) =
      smoothBoxHat σ a b y := by
  have hgauss_ft : ∀ s : ℝ,
      ∫ v : ℝ, ((gaussKernel σ (v - s) : ℝ) : ℂ) *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (y : ℂ))) =
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ))) *
          ((Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2)) : ℝ) : ℂ) := by
    intro s
    have hshift : ∫ v : ℝ, ((gaussKernel σ (v + s - s) : ℝ) : ℂ) *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((v + s : ℝ) : ℂ) * (y : ℂ))) =
        ∫ v : ℝ, ((gaussKernel σ (v - s) : ℝ) : ℂ) *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (y : ℂ))) :=
      MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun v : ℝ => ((gaussKernel σ (v - s) : ℝ) : ℂ) *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (y : ℂ)))) s
    rw [← hshift]
    have hrew : ∀ v : ℝ, ((gaussKernel σ (v + s - s) : ℝ) : ℂ) *
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((v + s : ℝ) : ℂ) * (y : ℂ))) =
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ))) *
          (((Real.sqrt (2 * Real.pi) * σ)⁻¹ : ℝ) : ℂ) *
          Complex.exp ((-(1 / (2 * σ ^ 2) : ℝ) : ℂ) * (v : ℂ) ^ 2 +
            (-(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))) * (v : ℂ)) := by
      intro v
      rw [add_sub_cancel_right]
      unfold gaussKernel
      rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
      have h1 : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ))) *
            (((Real.sqrt (2 * Real.pi) * σ)⁻¹ : ℝ) : ℂ) *
            Complex.exp ((-(1 / (2 * σ ^ 2) : ℝ) : ℂ) * (v : ℂ) ^ 2 +
              -(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) * (v : ℂ)) =
          (((Real.sqrt (2 * Real.pi) * σ)⁻¹ : ℝ) : ℂ) *
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ)) +
              ((-(1 / (2 * σ ^ 2) : ℝ) : ℂ) * (v : ℂ) ^ 2 +
                -(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) * (v : ℂ))) := by
        rw [Complex.exp_add (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ)))]; ring
      rw [h1]; congr 2; push_cast; ring
    simp_rw [hrew, integral_const_mul]
    have hb : ((-(1 / (2 * σ ^ 2) : ℝ) : ℂ)).re < 0 := by
      rw [Complex.neg_re, Complex.ofReal_re]; exact neg_lt_zero.mpr (by positivity)
    have hq := integral_cexp_quadratic hb (-(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))) 0
    simp only [add_zero] at hq
    rw [hq]
    have hcoeff : (((Real.sqrt (2 * Real.pi) * σ)⁻¹ : ℝ) : ℂ) *
        ((Real.pi : ℂ) / -(-(1 / (2 * σ ^ 2) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = 1 := by
      have hdiv : (Real.pi : ℂ) / -(-(1 / (2 * σ ^ 2) : ℝ) : ℂ) =
          (((2 * Real.pi * σ ^ 2 : ℝ) : ℂ)) := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hσ.ne']
      rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
        ← Complex.ofReal_mul]
      have hsq : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
      rw [hsq]
      have hne : Real.sqrt (2 * Real.pi) * σ ≠ 0 := by positivity
      rw [inv_mul_cancel₀ hne, Complex.ofReal_one]
    have hexp : Complex.exp (0 - (-(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))) ^ 2 /
          (4 * (-(1 / (2 * σ ^ 2) : ℝ) : ℂ))) =
        ((Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hnum : (-(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))) ^ 2 =
          -(4 * (Real.pi : ℂ) ^ 2 * (y : ℂ) ^ 2) := by
        linear_combination 4 * (Real.pi : ℂ) ^ 2 * (y : ℂ) ^ 2 * hI2
      rw [hnum]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hσ.ne']
      ring
    calc Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ))) *
          (((Real.sqrt (2 * Real.pi) * σ)⁻¹ : ℝ) : ℂ) *
          (((Real.pi : ℂ) / -(-(1 / (2 * σ ^ 2) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (0 - (-(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))) ^ 2 /
              (4 * (-(1 / (2 * σ ^ 2) : ℝ) : ℂ))))
        = Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (y : ℂ))) *
          ((((Real.sqrt (2 * Real.pi) * σ)⁻¹ : ℝ) : ℂ) *
            ((Real.pi : ℂ) / -(-(1 / (2 * σ ^ 2) : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) *
          Complex.exp (0 - (-(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))) ^ 2 /
            (4 * (-(1 / (2 * σ ^ 2) : ℝ) : ℂ))) := by ring
      _ = _ := by rw [hcoeff, mul_one, hexp]
  -- Swap `v` and `s` via Fubini
  have hrew_sb : ∀ v : ℝ, ((smoothBox σ a b v : ℝ) : ℂ) *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (y : ℂ))) =
      ∫ s in Set.Ioc a b, ((gaussKernel σ (v - s) : ℝ) : ℂ) *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (y : ℂ))) := by
    intro v
    unfold smoothBox
    rw [intervalIntegral.integral_of_le hab]
    have hcast : ((∫ s in Set.Ioc a b, gaussKernel σ (v - s) : ℝ) : ℂ) =
        ∫ s in Set.Ioc a b, ((gaussKernel σ (v - s) : ℝ) : ℂ) := by
      change Complex.ofRealCLM (∫ s in Set.Ioc a b, gaussKernel σ (v - s)) =
        ∫ s in Set.Ioc a b, Complex.ofRealCLM (gaussKernel σ (v - s))
      exact (Complex.ofRealCLM.integral_comp_comm
        ((gaussKernel_integrable hσ).comp_sub_left v).integrableOn).symm
    rw [hcast, ← integral_mul_const]
  simp_rw [hrew_sb]
  let K : ℝ × ℝ → ℂ := fun p =>
    ((gaussKernel σ (p.1 - p.2) : ℝ) : ℂ) *
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (p.1 : ℂ) * (y : ℂ)))
  have hK_norm : ∀ p : ℝ × ℝ, ‖K p‖ = gaussKernel σ (p.1 - p.2) := fun p => by
    dsimp only [K]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gaussKernel_nonneg hσ _),
      Complex.norm_exp]
    have hre : (-(2 * (Real.pi : ℂ) * Complex.I * (p.1 : ℂ) * (y : ℂ))).re = 0 := by
      have : -(2 * (Real.pi : ℂ) * Complex.I * (p.1 : ℂ) * (y : ℂ)) =
          ((-(2 * Real.pi * p.1 * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.mul_I_re, Complex.ofReal_im]; ring
    rw [hre, Real.exp_zero, mul_one]
  have hK_cont : Continuous K := by
    dsimp only [K]
    exact (Complex.continuous_ofReal.comp
      (gaussKernel_continuous.comp (continuous_fst.sub continuous_snd))).mul
      (Complex.continuous_exp.comp
        (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul continuous_const).neg))
  have hK_int : Integrable K (volume.prod (volume.restrict (Set.Ioc a b))) := by
    refine (MeasureTheory.integrable_prod_iff' hK_cont.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun s => ?_
      refine ((gaussKernel_integrable hσ).comp_sub_right s).mono'
        (hK_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => by rw [hK_norm])
    · have hconst : (fun s : ℝ => ∫ v : ℝ, ‖K (v, s)‖) = fun _ => (1 : ℝ) := by
        ext s
        simp_rw [hK_norm]
        rw [MeasureTheory.integral_sub_right_eq_self (μ := volume) (gaussKernel σ) s,
          integral_gaussKernel hσ]
      rw [hconst]
      exact integrable_const (1 : ℝ)
  rw [MeasureTheory.integral_integral_swap hK_int]
  simp_rw [hgauss_ft, integral_mul_const]
  unfold smoothBoxHat
  rw [intervalIntegral.integral_of_le hab]

end

end KcFirstPrimePlace
