import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SliceBilinear
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.MinorScale

/- Uniform Type II cancellation for long bilinear blocks. -/
open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGoldNine

namespace Slice

variable {K : Type} [Field K] [NumberField K]

def blockConst (K : Type) [Field K] [NumberField K] (C : ℕ) : ℝ :=
  2 * corrConst K C * (1 + 9 ^ deg K)

/-- Use the small volume if the dimensions are short compared to the target,
and the spacing estimate if the volume is large. -/
private lemma block_row {Q X M Y C : ℕ} {P : ℝ} {t : Fr K}
    (hX : 0 < X) (hP : 1 ≤ P) (hPdeg : (9 : ℝ) ^ deg K ≤ P)
    (hM : 8 * P ^ 5 ≤ M) (hY : P ^ 2 ≤ Y) (hlen : M * Y ≤ C * X)
    (hQ : 2 * P ^ (2 * deg K + 4) ≤ Q) (ht : ¬ major Q X t) :
    ∃ D : ℝ, 0 < D ∧
      (∀ y ∈ cube K Y, ∑ z ∈ cube K Y, loss t M P (y - z) ≤
        (1 + (9 : ℝ) ^ deg K) * (Y : ℝ) ^ deg K / D) ∧
      ((M : ℝ) * Y) ^ (deg K * 2) * P ≤ (((C : ℝ) + 1) * X) ^ (deg K * 2) * D := by
  have hP0 : 0 < P := by linarith
  by_cases h : (X : ℝ) ≤ P * M * Y
  · refine ⟨P, hP0, fun _ hy => row_minor hX hP hPdeg hM hY h hQ ht hy, ?_⟩
    have hle : (M : ℝ) * Y ≤ (C : ℝ) * X := by exact_mod_cast hlen
    have hle' : (M : ℝ) * Y ≤ ((C : ℝ) + 1) * X := by
      linarith [Nat.cast_nonneg (α := ℝ) X]
    gcongr
  · have hY1 : 1 ≤ Y := by exact_mod_cast (one_le_pow₀ hP).trans hY
    refine ⟨1, zero_lt_one, fun y _ => ?_, ?_⟩
    · rw [div_one]
      exact row_trivial t M hP hY1 y
    · have hpow : P ≤ P ^ (deg K * 2) := by
        simpa using pow_le_pow_right₀ hP (show 1 ≤ deg K * 2 by have := deg_pos K; omega)
      have hprod : (M : ℝ) * Y * P ≤ ((C : ℝ) + 1) * X := by
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) C) (Nat.cast_nonneg (α := ℝ) X)]
      rw [mul_one]
      calc
        _ ≤ ((M : ℝ) * Y) ^ (deg K * 2) * P ^ (deg K * 2) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = ((M : ℝ) * Y * P) ^ (deg K * 2) := (mul_pow _ _ _).symm
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hprod _

lemma block_bound {Q X M Y C : ℕ} {P : ℝ} {t : Fr K}
    (hX : 0 < X) (hP : 1 ≤ P) (hPdeg : (9 : ℝ) ^ deg K ≤ P)
    (hht : ht (1 : 𝓞 K) ≤ M) (hM : 8 * P ^ 5 ≤ M) (hY : P ^ 2 ≤ Y)
    (hlen : M * Y ≤ C * X) (hQ : 2 * P ^ (2 * deg K + 4) ≤ Q)
    (ht : ¬ major Q X t) (c : ℤ) (a b : 𝓞 K → ℂ)
    (ha : (∑ m ∈ cube K M, ‖a m‖ ^ 2) ≤ (M : ℝ) ^ deg K * (Real.log (X : ℝ)) ^ C)
    (hb : (∑ y ∈ cube K Y, ‖b y‖ ^ 2) ≤ (Y : ℝ) ^ deg K * (Real.log (X : ℝ)) ^ C) :
    ‖∑ m ∈ cube K M, ∑ y ∈ cube K Y,
      a m * b y * (bump c X (m * y) : ℂ) * wave t (m * y)‖ ^ 2 * P ≤
      blockConst K C * ((C : ℝ) + 1) ^ (deg K * 2) * (X : ℝ) ^ (deg K * 2) *
        Real.log (X : ℝ) ^ (C * 2) := by
  have hP0 : 0 < P := by linarith
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by linarith [one_le_pow₀ (n := 5) hP]
    exact_mod_cast this
  have hlog := Real.log_natCast_nonneg X
  have hc := corrConst_pos K C
  obtain ⟨D, hD, hrow, hprod⟩ := block_row hX hP hPdeg hM hY hlen hQ ht
  have hbound := bilinear_sq hX hM1 hht hlen hP c t a b hrow
  have hratio : ((M : ℝ) * Y) ^ (deg K * 2) * P / D ≤ (((C : ℝ) + 1) * X) ^ (deg K * 2) :=
    (div_le_iff₀ hD).mpr hprod
  have hconst : 0 ≤ blockConst K C := by unfold blockConst; positivity
  refine (mul_le_mul_of_nonneg_right hbound hP0.le).trans ?_
  calc
    _ ≤ ((M : ℝ) ^ deg K * Real.log (X : ℝ) ^ C) *
        (2 * (((Y : ℝ) ^ deg K * Real.log (X : ℝ) ^ C) *
          (corrConst K C * (M : ℝ) ^ deg K *
            ((1 + (9 : ℝ) ^ deg K) * (Y : ℝ) ^ deg K / D)))) * P := by gcongr
    _ = blockConst K C * (((M : ℝ) * Y) ^ (deg K * 2) * P / D) *
        Real.log (X : ℝ) ^ (C * 2) := by
      unfold blockConst
      rw [mul_pow, pow_mul, pow_mul, pow_mul]
      ring
    _ ≤ blockConst K C * (((C : ℝ) + 1) * X) ^ (deg K * 2) *
        Real.log (X : ℝ) ^ (C * 2) := by gcongr
    _ = _ := by rw [mul_pow, ← mul_assoc (blockConst K C)]

end Slice

/-- Minor arc Type II estimate with an arbitrary power of logarithmic saving
and independent square sum bounds for the two coefficient families. -/
theorem typeII_bound (K : Type) [Field K] [NumberField K] (c : ℤ) (B C : ℕ) :
    ∃ D A : ℕ, ∀ᶠ X : ℕ in atTop, ∀ M Y : ℕ,
      scale D X ≤ M → scale D X ≤ Y → M * Y ≤ C * X →
      ∀ a b : 𝓞 K → ℂ,
      (∑ m ∈ cube K M, ‖a m‖ ^ 2) ≤ (M : ℝ) ^ deg K * (Real.log (X : ℝ)) ^ C →
      (∑ y ∈ cube K Y, ‖b y‖ ^ 2) ≤ (Y : ℝ) ^ deg K * (Real.log (X : ℝ)) ^ C →
      ∀ t : Fr K, ¬ major (scale A X) X t →
      ‖∑ m ∈ cube K M, ∑ y ∈ cube K Y,
        a m * b y * (bump c X (m * y) : ℂ) * wave t (m * y)‖ ≤ skipBound K B X := by
  let H := B * 2 + C * 2 + 1
  refine ⟨H * 5 + 1, H * (2 * deg K + 4) + 1, ?_⟩
  filter_upwards [eventually_gt_atTop 0, Minor.log_ge 1, Minor.log_ge (9 ^ deg K),
    Minor.log_ge (ht (1 : 𝓞 K)),
    Minor.log_ge (Slice.blockConst K C * ((C : ℝ) + 1) ^ (deg K * 2)),
    Minor.scale_large (H * 5) 8, Minor.scale_large (H * (2 * deg K + 4)) 2]
    with X hX hlog hdeg hht hconst hsize hmajor
  intro M Y hM hY hlen a b ha hb t hminor
  let L := Real.log (X : ℝ)
  let P := L ^ H
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hlog
  have hLP : L ≤ P := by simpa using pow_le_pow_right₀ hlog (show 1 ≤ H by unfold H; omega)
  have hP : 1 ≤ P := hlog.trans hLP
  have hP0 : 0 < P := hL.trans_le hLP
  rw [pow_mul] at hsize hmajor
  have hM' : 8 * P ^ 5 ≤ M := hsize.trans (by exact_mod_cast hM)
  have hY' : P ^ 2 ≤ Y := by
    have h1 : 8 * P ^ 5 ≤ Y := hsize.trans (by exact_mod_cast hY)
    linarith [pow_le_pow_right₀ hP (by decide : 2 ≤ 5), pow_nonneg hP0.le 5]
  have hht' : ht (1 : 𝓞 K) ≤ M := by
    have h1 : P ≤ P ^ 5 := by simpa using pow_le_pow_right₀ hP (by decide : 1 ≤ 5)
    linarith only [hht.trans hLP, h1, hP0, hM']
  have hs := Slice.block_bound hX hP (hdeg.trans hLP) hht' hM' hY' hlen hmajor hminor c a b ha hb
  apply (sq_le_sq₀ (norm_nonneg _) (Minor.skip_nonneg K B X)).mp
  apply le_of_mul_le_mul_right _ hP0
  refine hs.trans ?_
  calc
    _ ≤ L * (X : ℝ) ^ (deg K * 2) * L ^ (C * 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity)
    _ = skipBound K B X ^ 2 * P := by
      change _ = ((X : ℝ) ^ deg K / L ^ B) ^ 2 * L ^ (B * 2 + C * 2 + 1)
      rw [pow_succ L (B * 2 + C * 2), pow_add, pow_mul L B, pow_mul (X : ℝ)]
      field_simp

end CMGoldNine
end
