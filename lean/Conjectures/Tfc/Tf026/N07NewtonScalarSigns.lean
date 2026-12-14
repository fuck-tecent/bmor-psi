import Conjectures.Tfc.Tf026.N07NewtonPohozaev

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
The exact rational G3 coefficients of the existing Newton proof. These signs
do not assert existence of the inverse profile or positivity of its Y function.
-/

noncomputable section

namespace TfcTf000.NewtonScalarSigns

def kPrime (p q x : ℝ) : ℝ :=
  ((2 - p) ^ 2 / 2 + (q - p) ^ 2 / q * x) / ((2 - p) + (q - p) * x)

def crossingThreshold (N p q : ℝ) : ℝ :=
  q * (2 - p) * (N * p - N - 2) / ((q - p) * ((N + 2) * q - 2 * N * p))

theorem primitive_factor_positive {p q : ℝ} (hp : 0 < p) (hq : 2 < q) :
    0 < (q - p) / q - (2 - p) / 2 := by
  have hq0 : 0 < q := by linarith
  have hid : (q - p) / q - (2 - p) / 2 = p * (q - 2) / (2 * q) := by
    field_simp [hq0.ne']
    <;> ring
  rw [hid]
  positivity

theorem kPrime_hasDerivAt {p q x : ℝ} (hq : q ≠ 0)
    (hden : (2 - p) + (q - p) * x ≠ 0) :
    HasDerivAt (kPrime p q)
      ((2 - p) * (q - p) * ((q - p) / q - (2 - p) / 2) /
        ((2 - p) + (q - p) * x) ^ 2) x := by
  have hn := (hasDerivAt_const x ((2 - p) ^ 2 / 2)).add
    ((hasDerivAt_id x).const_mul ((q - p) ^ 2 / q))
  have hd := (hasDerivAt_const x (2 - p)).add ((hasDerivAt_id x).const_mul (q - p))
  apply (hn.div hd hden).congr_deriv
  dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
  field_simp [hq, hden]
  <;> ring

theorem kPrime_sub_tail {p q x : ℝ} (hq : q ≠ 0)
    (hden : (2 - p) + (q - p) * x ≠ 0) :
    kPrime p q x - (q - p) / q =
      (p - 2) * ((q - p) / q - (2 - p) / 2) / ((2 - p) + (q - p) * x) := by
  unfold kPrime
  field_simp [hq, hden]
  <;> ring

theorem kPrime_ge_tail_of_compact {p q x : ℝ} (hp : 2 ≤ p) (hpq : p < q)
    (hden : 0 < (2 - p) + (q - p) * x) :
    (q - p) / q ≤ kPrime p q x := by
  have hq : 2 < q := lt_of_le_of_lt hp hpq
  have hpos := primitive_factor_positive (by linarith : 0 < p) hq
  have hid := kPrime_sub_tail (by linarith : q ≠ 0) hden.ne'
  have hnon : 0 ≤ (p - 2) * ((q - p) / q - (2 - p) / 2) /
      ((2 - p) + (q - p) * x) := div_nonneg (mul_nonneg (by linarith) hpos.le) hden.le
  linarith

theorem tail_above_dimension_threshold {N p q : ℝ} (hN : 0 < N) (hq : 0 < q)
    (hadm : 2 * N * p < (N + 2) * q) :
    (N - 2) / (2 * N) < (q - p) / q := by
  apply (div_lt_div_iff₀ (by positivity : 0 < 2 * N) hq).2
  nlinarith

theorem kPrime_compact_strict_sign {N p q x : ℝ} (hN : 0 < N)
    (hp : 2 ≤ p) (hpq : p < q) (hadm : 2 * N * p < (N + 2) * q)
    (hden : 0 < (2 - p) + (q - p) * x) :
    (N - 2) / (2 * N) < kPrime p q x := by
  exact lt_of_lt_of_le (tail_above_dimension_threshold hN (by linarith) hadm)
    (kPrime_ge_tail_of_compact hp hpq hden)

theorem kPrime_at_jump {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    kPrime p q (q * (p - 2) / (2 * (q - p))) = 1 := by
  have hq : q ≠ 0 := by linarith
  have hqp : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
  have hden : (2 - p) + (q - p) * (q * (p - 2) / (2 * (q - p))) =
      (p - 2) * (q - 2) / 2 := by
    field_simp [hqp]
    <;> ring
  have hdenpos : 0 < (p - 2) * (q - 2) / 2 := by
    apply div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  unfold kPrime
  rw [hden]
  apply (div_eq_iff hdenpos.ne').2
  field_simp [hq, hqp]
  <;> ring

theorem crossingThreshold_pos {N p q : ℝ} (hN : 0 < N) (hp : p < 2)
    (hq : 0 < q) (hpq : p < q) (hlower : N + 2 < N * p)
    (hupper : 2 * N * p < (N + 2) * q) :
    0 < crossingThreshold N p q := by
  unfold crossingThreshold
  exact div_pos (mul_pos (mul_pos hq (sub_pos.mpr hp)) (by linarith))
    (mul_pos (sub_pos.mpr hpq) (by linarith))

/-- Exact single-crossing numerator, without an omitted lower-order term. -/
theorem kPrime_sub_threshold {N p q x : ℝ} (hN : N ≠ 0) (hq : q ≠ 0)
    (hden : (2 - p) + (q - p) * x ≠ 0) :
    kPrime p q x - (N - 2) / (2 * N) =
      ((q - p) * ((N + 2) * q - 2 * N * p) * x - q * (2 - p) * (N * p - N - 2)) /
        (2 * N * q * ((2 - p) + (q - p) * x)) := by
  unfold kPrime
  field_simp [hN, hq, hden]
  <;> ring

theorem kPrime_subcritical_sign_iff {N p q x : ℝ} (hN : 0 < N)
    (hp : p < 2) (hq : 0 < q) (hpq : p < q)
    (hupper : 2 * N * p < (N + 2) * q) (hx : 0 ≤ x) :
    (N - 2) / (2 * N) < kPrime p q x ↔ crossingThreshold N p q < x := by
  have hden : 0 < (2 - p) + (q - p) * x := by
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr hp) (mul_nonneg (sub_pos.mpr hpq).le hx)
  have hA : 0 < (q - p) * ((N + 2) * q - 2 * N * p) :=
    mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hupper)
  rw [← sub_pos, kPrime_sub_threshold hN.ne' hq.ne' hden.ne',
    div_pos_iff_of_pos_right (by positivity : 0 < 2 * N * q * ((2 - p) + (q - p) * x)),
    sub_pos]
  unfold crossingThreshold
  rw [div_lt_iff₀ hA]
  ring_nf

end TfcTf000.NewtonScalarSigns
