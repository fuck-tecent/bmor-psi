import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.EulerBoundsV1

open Filter

noncomputable section

namespace TernaryFootprint

def scaleU (H : ℕ) : ℝ := (H : ℝ) ^ ((1 : ℝ) / 256)

lemma rpow_pow_nat (x a : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (x ^ a) ^ n = x ^ (a * (n : ℝ)) :=
  (Real.rpow_natCast (x ^ a) n).symm.trans (Real.rpow_mul hx a (n : ℝ)).symm

lemma scaleU_properties (H : ℕ) (hH : 1 ≤ H) :
    1 ≤ scaleU H ∧ 0 ≤ theta H ∧
    scaleU H ^ 3 * theta H ^ 2 ≤ theta H ∧
    (H : ℝ) ^ ((3 : ℝ) / 4) * scaleU H ^ 14 ≤ (H : ℝ) * theta H := by
  have hh : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hp : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le zero_lt_one hh
  refine ⟨Real.one_le_rpow hh (by norm_num), Real.rpow_nonneg hp.le _, ?_, ?_⟩
  · change ((H : ℝ) ^ ((1 : ℝ) / 256)) ^ 3 *
      ((H : ℝ) ^ (-(1 : ℝ) / 32)) ^ 2 ≤ (H : ℝ) ^ (-(1 : ℝ) / 32)
    rw [rpow_pow_nat _ _ hp.le 3, rpow_pow_nat _ _ hp.le 2, ← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
  · change (H : ℝ) ^ ((3 : ℝ) / 4) * ((H : ℝ) ^ ((1 : ℝ) / 256)) ^ 14 ≤
      (H : ℝ) * (H : ℝ) ^ (-(1 : ℝ) / 32)
    rw [rpow_pow_nat _ _ hp.le 14, ← Real.rpow_add hp]
    calc
      (H : ℝ) ^ ((3 : ℝ) / 4 + (1 / 256) * 14) ≤
          (H : ℝ) ^ (1 + (-(1 : ℝ) / 32)) :=
        Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
      _ = (H : ℝ) * (H : ℝ) ^ (-(1 : ℝ) / 32) := by rw [Real.rpow_add hp, Real.rpow_one]

lemma one_le_X_theta (X H : ℕ) (hH : 1 ≤ H) (hHX : H ^ 30 ≤ X) :
    1 ≤ (X : ℝ) * theta H := by
  have hh : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hp : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le zero_lt_one hh
  have hpow : H ≤ H ^ 30 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hH (by norm_num : 1 ≤ 30)
  have hle : (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast hpow.trans hHX
  calc
    1 ≤ (H : ℝ) ^ (1 + (-(1 : ℝ) / 32)) := Real.one_le_rpow hh (by norm_num)
    _ = (H : ℝ) * theta H := by simp only [theta, Real.rpow_add hp, Real.rpow_one]
    _ ≤ (X : ℝ) * theta H := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hp.le _)

lemma eventual_log_scale :
    ∃ H₀ : ℕ, ∀ H X : ℕ, H₀ ≤ H → 1 ≤ H → 1 ≤ X → X < (H + 1) ^ 30 →
      Real.log (3 * (X : ℝ)) ≤ scaleU H := by
  let δ : ℝ := 1 / 256
  let D : ℝ := Real.log 3 + 30 * Real.log 2
  have hδ : 0 < δ := by dsimp [δ]; norm_num
  have hs := (isLittleO_log_rpow_atTop hδ).def (by norm_num : (0 : ℝ) < 1 / 60)
  have hb : ∀ᶠ x : ℝ in atTop, 2 * D ≤ x ^ δ :=
    (tendsto_rpow_atTop hδ).eventually_ge_atTop (2 * D)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (hs.and hb)
  obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.mp hn
  refine ⟨H₀, ?_⟩
  intro H X hH₀H hH hX hXH
  have hh : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hp : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le zero_lt_one hh
  obtain ⟨hsmall, hlarge⟩ := hH₀ H hH₀H
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hh),
    abs_of_nonneg (Real.rpow_nonneg hp.le δ)] at hsmall
  have hbound : (X : ℝ) ≤ (2 * (H : ℝ)) ^ 30 := by
    have hn : X ≤ (2 * H) ^ 30 :=
      (Nat.le_of_lt hXH).trans (Nat.pow_le_pow_left (by omega : H + 1 ≤ 2 * H) 30)
    exact_mod_cast hn
  have hid : Real.log (3 * (2 * (H : ℝ)) ^ 30) = D + 30 * Real.log (H : ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) hp.ne']
    dsimp [D]
    ring
  calc
    Real.log (3 * (X : ℝ)) ≤ Real.log (3 * (2 * (H : ℝ)) ^ 30) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hbound (by norm_num))
    _ = D + 30 * Real.log (H : ℝ) := hid
    _ ≤ (H : ℝ) ^ δ := by linarith only [hsmall, hlarge]
    _ = scaleU H := rfl

lemma oddFactors_scale_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X H S : ℕ, 1 ≤ H → X < (H + 1) ^ 30 →
      0 < S → S ≤ 4 * X → oddFactors S ≤ C * scaleU H := by
  let ε : ℝ := 1 / 7680
  have hε : 0 < ε := by dsimp [ε]; norm_num
  obtain ⟨C, hC, hbound⟩ := oddFactors_rpow_bound hε
  let A : ℝ := 4 * (2 : ℝ) ^ 30
  refine ⟨C * A ^ ε, by dsimp [A]; positivity, ?_⟩
  intro X H S hH hXH hS hS4
  have hh : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hp : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le zero_lt_one hh
  have hxn : X ≤ (2 * H) ^ 30 :=
    (Nat.le_of_lt hXH).trans (Nat.pow_le_pow_left (by omega : H + 1 ≤ 2 * H) 30)
  have hx : (X : ℝ) ≤ (2 : ℝ) ^ 30 * (H : ℝ) ^ 30 := by
    have : (X : ℝ) ≤ (2 * (H : ℝ)) ^ 30 := by exact_mod_cast hxn
    simpa only [mul_pow] using this
  have hs : (S : ℝ) ≤ A * (H : ℝ) ^ 30 := by
    have hsr : (S : ℝ) ≤ 4 * (X : ℝ) := by exact_mod_cast hS4
    dsimp [A]
    nlinarith only [hsr, hx]
  calc
    oddFactors S ≤ C * (S : ℝ) ^ ε := hbound S hS
    _ ≤ C * (A * (H : ℝ) ^ 30) ^ ε :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg S) hs hε.le) hC.le
    _ = C * (A ^ ε * ((H : ℝ) ^ 30) ^ ε) := by rw [Real.mul_rpow (by dsimp [A]; positivity) (by positivity)]
    _ = C * (A ^ ε * (H : ℝ) ^ ((30 : ℝ) * ε)) :=
      congrArg (fun z : ℝ => C * (A ^ ε * z)) (Real.rpow_natCast_mul hp.le 30 ε).symm
    _ = (C * A ^ ε) * scaleU H := by
      have he : (30 : ℝ) * ε = 1 / 256 := by dsimp [ε]; norm_num
      rw [he]
      dsimp [scaleU]
      ring

end TernaryFootprint
