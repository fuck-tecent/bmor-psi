import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.PowerRows

noncomputable section
open Finset
namespace KcNpcShift.Gram

def weight (d D : ℕ) : ℝ := 1 / (64 * ((d : ℝ) + 1) * (D : ℝ))

theorem weight_spec (d D : ℕ) (hD : 1 ≤ D) :
    0 < weight d D ∧ weight d D ≤ 1 ∧
    3 * (4 * weight d D * (D : ℝ)) ≤ 1 - 2 * weight d D ∧
    2 * weight d D * ((d : ℝ) + 1) ≤ 1 / (16 * (D : ℝ)) := by
  have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h2 : 0 < (D : ℝ) := by linarith
  let w := weight d D
  have hw : 0 < w := by unfold w weight; positivity
  have he : 64 * w * ((d : ℝ) + 1) * D = 1 := by
    unfold w weight
    field_simp
  have ha : 64 * w * (D : ℝ) ≤ 1 := by
    nlinarith only [he, show 0 ≤ w * (d : ℝ) * (D : ℝ) by positivity]
  have hb := mul_le_mul_of_nonneg_left h1 hw.le
  refine ⟨hw, ?_, ?_, ?_⟩
  · change w ≤ 1
    linarith
  · change 3 * (4 * w * (D : ℝ)) ≤ 1 - 2 * w
    linarith
  · apply (le_div_iff₀ (by positivity : 0 < 16 * (D : ℝ))).mpr
    change 2 * w * ((d : ℝ) + 1) * (16 * (D : ℝ)) ≤ 1
    linarith only [he]

private theorem decay {t N w : ℝ} {d D : ℕ}
    (ht : 1 ≤ t) (hN : 1 ≤ N) (htN : t ≤ N ^ (d + 1))
    (hw : 0 ≤ w) (hex : 2 * w * ((d : ℝ) + 1) ≤ 1 / (16 * (D : ℝ))) :
    (2 * t ^ (4*w)) ^ (-(1 : ℝ) / 2) + N ^ (-(1 : ℝ) / (16 * (D : ℝ))) ≤
      2 * t ^ (-(2*w)) := by
  have ht0 : 0 < t := by linarith
  have hn0 : 0 < N := by linarith
  have h1 : (2 * t ^ (4*w)) ^ (-(1 : ℝ) / 2) ≤ t ^ (-(2*w)) := by
    calc
      _ ≤ (t ^ (4*w)) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (by linarith only [show 0 ≤ t ^ (4*w) by positivity]) (by norm_num)
      _ = _ := by rw [← Real.rpow_mul ht0.le, show 4*w * (-(1 : ℝ) / 2) = -(2*w) by ring]
  have h2 : N ^ (-(1 : ℝ) / (16 * (D : ℝ))) ≤ t ^ (-(2*w)) := by
    calc
      _ ≤ N ^ (((d + 1 : ℕ) : ℝ) * (-(2*w))) := by
        apply Real.rpow_le_rpow_of_exponent_le hN
        push_cast
        rw [neg_div]
        linarith only [hex]
      _ = (N ^ (d+1)) ^ (-(2*w)) := by
        rw [Real.rpow_mul hn0.le, Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos ht0 htN (by linarith)
  linarith only [h1,h2]

/-- The same bound for all row lengths. The scale factor 2 keeps the inverse
estimate applicable even at a singleton. -/
theorem rows_of_minor (d D J : ℕ) (N L C w : ℝ) (f : ℤ → ℝ)
    (hJ : 1 ≤ J) (hN : 1 ≤ N) (hL : 0 ≤ L) (hLN : L ≤ N)
    (hsize : (J : ℝ) ≤ L * N ^ d) (hC : 0 ≤ C)
    (hw : 0 ≤ w) (hrow : 3 * (4*w*(D : ℝ)) ≤ 1 - 2*w)
    (hdec : 2*w*((d : ℝ)+1) ≤ 1 / (16 * (D : ℝ)))
    (hbound : ∀ j ∈ Icc (-(J : ℤ)) (J : ℤ), f j ≤ C * N)
    (hminor : ∀ j ∈ Icc (-(J : ℤ)) (J : ℤ), ∀ U : ℝ, 2 ≤ U →
      (¬ ∃ q : ℕ, ∃ a : ℤ, 1 ≤ q ∧ (q : ℝ) ≤ U ^ D ∧
        |(q : ℝ) * tone J j - (a : ℝ)| ≤ U ^ D / N ^ d) →
      f j ≤ C * N * (U ^ (-(1 : ℝ) / 2) + N ^ (-(1 : ℝ) / (16 * (D : ℝ))))) :
    ∀ S : Finset ℤ, S ⊆ Icc (-(J : ℤ)) (J : ℤ) → S.Nonempty → S.card ≤ J →
      ∑ j ∈ S, f j ≤ (rowCost L ((2 : ℝ) ^ D) * (2*C)) * N *
        (S.card : ℝ) ^ (1 - 2*w) := by
  have hN0 : 0 < N := by linarith
  have hC0 : 0 ≤ C * N := mul_nonneg hC hN0.le
  have hJ' : (J : ℝ) ≤ N ^ (d+1) := by
    rw [pow_succ, mul_comm]
    exact hsize.trans (mul_le_mul_of_nonneg_right hLN (by positivity))
  intro S hS he hcard
  rw [mul_assoc (rowCost L ((2 : ℝ)^D)) (2*C) N]
  refine row_sum J (N ^ d) L (2*C*N) ((2 : ℝ)^D) (4*w*(D : ℝ)) w f hJ
    (by positivity) hL hsize (by positivity) (one_le_pow₀ (by norm_num))
    (by positivity) hrow ?_ ?_ S hS he hcard
  · intro j hj
    linarith only [hbound j hj, hC0]
  · intro t ht htJ j hj hbig
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have ht0 : 0 < (t : ℝ) := by linarith
    have htN : (t : ℝ) ≤ N ^ (d+1) :=
      le_trans (by exact_mod_cast htJ : (t : ℝ) ≤ (J : ℝ)) hJ'
    let U := 2 * (t : ℝ) ^ (4*w)
    have hU : 2 ≤ U := by
      unfold U
      linarith only [Real.one_le_rpow ht1 (show 0 ≤ 4*w by positivity)]
    have hpow : U ^ D = (2 : ℝ)^D * (t : ℝ) ^ (4*w*(D : ℝ)) := by
      unfold U
      rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ (4*w)) D, ← Real.rpow_mul ht0.le]
    rw [← hpow]
    by_contra hnone
    have hsmall := hminor j hj U hU hnone
    have hdecay := decay ht1 hN htN hw hdec
    apply (not_le.mpr hbig)
    calc
      _ ≤ C * N * (2 * (t : ℝ) ^ (-(2*w))) :=
        hsmall.trans (mul_le_mul_of_nonneg_left hdecay hC0)
      _ = _ := by ring

end KcNpcShift.Gram
end
